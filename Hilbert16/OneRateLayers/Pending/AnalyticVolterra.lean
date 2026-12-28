import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.AdditivePrimitives.PolydiscCauchy
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
/-!
# Volterra equations with analytic parameters
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter MeasureTheory
open Hilbert16.AdditivePrimitives

set_option maxHeartbeats 2000000 in
private theorem analyticOnNhd_of_tendstoUniformlyOn_cauchy {n : ℕ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {f : ℕ → (Fin n → ℂ) → ℂ} {g : (Fin n → ℂ) → ℂ}
    (hf : ∀ k, AnalyticOnNhd ℂ (f k) U)
    (hfg : TendstoUniformlyOn f g atTop U) : AnalyticOnNhd ℂ g U := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := (Metric.isOpen_iff.mp hU) x hx
  let R : ℝ := r / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hRr : R < r := by dsimp [R]; linarith
  let S : Set (Fin n → ℂ) := Metric.closedBall 0 R
  have hshiftMaps : MapsTo (fun y : Fin n → ℂ => x + y) S U := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖x + y - x‖ = ‖y‖ := by congr 1 <;> abel
      _ ≤ R := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hy
      _ < r := hRr
  have hshift : TendstoUniformlyOn (fun k y => f k (x + y)) (fun y => g (x + y)) atTop S := by
    have h := hfg.comp (fun y : Fin n → ℂ => x + y)
    exact h.mono fun y hy => hshiftMaps hy
  have hfShiftCont : ∀ k, ContinuousOn (fun y : Fin n → ℂ => f k (x + y)) S := by
    intro k
    have hc := (hf k).continuousOn
    exact hc.comp (continuousOn_const.add continuousOn_id) hshiftMaps
  have hgShiftCont : ContinuousOn (fun y : Fin n → ℂ => g (x + y)) S :=
    hshift.continuousOn (Filter.Frequently.of_forall hfShiftCont)
  have hfShiftDiff : ∀ k, DifferentiableOn ℂ (fun y : Fin n → ℂ => f k (x + y)) S := by
    intro k y hy
    have hxy : x + y ∈ U := hshiftMaps hy
    have hmap : AnalyticAt ℂ (fun z : Fin n → ℂ => x + z) y :=
      analyticAt_const.add analyticAt_id
    exact ((hf k (x + y) hxy).comp hmap).differentiableAt.differentiableWithinAt
  let Bseq : ℕ → C((Fin n → PolydiscCauchy.RadiusCircle R), ℂ) := fun k =>
    PolydiscCauchy.torusBoundary (le_of_lt hR) (fun y => f k (x + y))
      (hfShiftCont k)
  let B : C((Fin n → PolydiscCauchy.RadiusCircle R), ℂ) :=
    PolydiscCauchy.torusBoundary (le_of_lt hR) (fun y => g (x + y)) hgShiftCont
  have hboundary : Tendsto Bseq atTop (nhds B) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hε' : 0 < ε / 2 := by linarith
    have huniform := (Metric.tendstoUniformlyOn_iff.mp hshift) (ε / 2) hε'
    filter_upwards [huniform] with k hk
    have hdist : dist (Bseq k) B ≤ ε / 2 := by
      apply (ContinuousMap.dist_le (by positivity)).2
      intro ζ
      have hζ := hk (PolydiscCauchy.torusVal n R ζ)
        (PolydiscCauchy.torusVal_mem_closedBall (le_of_lt hR) ζ)
      have hpoint : dist (Bseq k ζ) (B ζ) < ε / 2 := by
        simpa [Bseq, B, PolydiscCauchy.torusBoundary, PolydiscCauchy.torusVal,
          Function.comp_def, dist_comm] using hζ
      exact hpoint.le
    exact lt_of_le_of_lt hdist (by linarith)
  have hCT : ∀ y ∈ Metric.ball (0 : Fin n → ℂ) R,
      Tendsto (fun k => PolydiscCauchy.cauchyTransform (le_of_lt hR) (Bseq k) y)
        atTop (nhds (PolydiscCauchy.cauchyTransform (le_of_lt hR) B y)) := by
    intro y hy
    let Q : C((Fin n → PolydiscCauchy.RadiusCircle R), ℂ) :=
      ∏ j, PolydiscCauchy.torusResolvent j y
    have hmul : Continuous fun b : C((Fin n → PolydiscCauchy.RadiusCircle R), ℂ) => b * Q :=
      continuous_id.mul continuous_const
    have hmulT : Tendsto (fun k => Bseq k * Q) atTop (nhds (B * Q)) :=
      (hmul.tendsto B).comp hboundary
    have hlinT : Tendsto
        (fun k => PolydiscCauchy.iteratedCauchyFunctional R (le_of_lt hR) n (Bseq k * Q))
        atTop (nhds (PolydiscCauchy.iteratedCauchyFunctional R (le_of_lt hR) n (B * Q))) :=
      ((PolydiscCauchy.iteratedCauchyFunctional R (le_of_lt hR) n).continuous.tendsto (B * Q)).comp hmulT
    simpa [PolydiscCauchy.cauchyTransform, Q] using hlinT
  have hpointwise : ∀ y ∈ Metric.ball (0 : Fin n → ℂ) R,
      (fun v => g (x + v)) y = PolydiscCauchy.cauchyTransform (le_of_lt hR) B y := by
    intro y hy
    have hfty : Tendsto (fun k => f k (x + y)) atTop (nhds (g (x + y))) :=
      hshift.tendsto_at (Metric.ball_subset_closedBall hy)
    have heq (k : ℕ) : PolydiscCauchy.cauchyTransform (le_of_lt hR) (Bseq k) y = f k (x + y) :=
      PolydiscCauchy.cauchyTransform_eq hR (hfShiftDiff k) hy
    have hseq : (fun k => f k (x + y)) =
        fun k => PolydiscCauchy.cauchyTransform (le_of_lt hR) (Bseq k) y := by
      funext k
      exact (heq k).symm
    rw [hseq] at hfty
    exact tendsto_nhds_unique hfty (hCT y hy)
  have hCauchyAnalytic :=
    PolydiscCauchy.analyticAt_cauchyTransform hR B (Metric.mem_ball_self hR)
  have hgShiftAnalytic : AnalyticAt ℂ (fun y => g (x + y)) 0 := by
    apply hCauchyAnalytic.congr
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)] with y hy
    exact (hpointwise y hy).symm
  have htranslate : AnalyticAt ℂ (fun y : Fin n → ℂ => y - x) x :=
    analyticAt_id.sub analyticAt_const
  have hgShiftAt : AnalyticAt ℂ (fun y => g (x + y)) (x - x) := by
    simpa only [sub_self] using hgShiftAnalytic
  have hcomp := hgShiftAt.comp (f := fun y : Fin n → ℂ => y - x) htranslate
  simpa [Function.comp_def, add_sub_cancel_left] using hcomp

/- Proof sketch. Transport `P` to `Fin d → ℂ` by a continuous ℂ-linear equivalence (finite dimension) to use `ParamAnalytic` and `analyticOnNhd_of_tendstoUniformlyOn`. Picard iterates `u 0 p τ = y₀ p`, `u (k+1) p τ = y₀ p + ∫ σ in 0..τ, G p σ (u k p σ)`. By induction: `‖u k p τ - y₀ p‖ ≤ ρ` (since `‖G‖ ≤ M`, `0 ≤ M` as `Ω` is nonempty, `∫ M ≤ ρ`), so values stay in `closedBall (y₀ p) ρ ⊆ Ω`; `(p, τ) ↦ u k p τ` is continuous on `U ×ˢ Icc 0 1` and analytic in `p` (`ParamAnalytic.analyticOnNhd_integral`, `ParamAnalytic.continuousOn_primitive`); `‖u (k+1) p τ - u k p τ‖ ≤ ρ / 2 ^ k` uniformly (Lipschitz `L`, `∫ L ≤ 1/2`). The iterates converge uniformly on `U ×ˢ Icc 0 1`; the limit is analytic in `p` for each `τ`, jointly continuous, within `ρ` of `y₀ p`, and satisfies the integral equation (pass to the limit in the integrand with the Lipschitz bound). Real case: if `y₀ p` and `G p σ` are real on real states, every iterate is real (`im` commutes with the interval integral), hence the limit. -/
set_option maxHeartbeats 10000000 in
/-- Analytic dependence on parameters of the solution of a Volterra equation whose integrand is integrably bounded and integrably Lipschitz with total Lipschitz mass at most `1/2`. -/
theorem exists_analytic_volterra {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] {U : Set P} (hU : IsOpen U) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {y₀ : P → ℂ} (hy₀ : AnalyticOnNhd ℂ y₀ U) {G : P → ℝ → ℂ → ℂ}
    (hGa : ∀ σ ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun x : P × ℂ => G x.1 σ x.2) (U ×ˢ Ω))
    (hGc : ContinuousOn (fun x : P × ℝ × ℂ => G x.1 x.2.1 x.2.2) (U ×ˢ (Icc 0 1 ×ˢ Ω)))
    {ρ : ℝ} (hρ : 0 < ρ) (hball : ∀ p ∈ U, Metric.closedBall (y₀ p) ρ ⊆ Ω)
    {M L : P → ℝ → ℝ}
    (hM : ∀ p ∈ U, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ω, ‖G p σ y‖ ≤ M p σ)
    (hL : ∀ p ∈ U, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ω, ∀ y' ∈ Ω,
      ‖G p σ y - G p σ y'‖ ≤ L p σ * ‖y - y'‖)
    (hMi : ∀ p ∈ U, IntervalIntegrable (M p) volume 0 1 ∧ ∫ σ in (0 : ℝ)..1, M p σ ≤ ρ)
    (hLi : ∀ p ∈ U, IntervalIntegrable (L p) volume 0 1 ∧ ∫ σ in (0 : ℝ)..1, L p σ ≤ 1 / 2) :
    ∃ u : P → ℝ → ℂ,
      (∀ τ ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun p => u p τ) U) ∧
      ContinuousOn (fun x : P × ℝ => u x.1 x.2) (U ×ˢ Icc 0 1) ∧
      (∀ p ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, ‖u p τ - y₀ p‖ ≤ ρ ∧
        u p τ = y₀ p + ∫ σ in (0 : ℝ)..τ, G p σ (u p σ)) ∧
      (∀ p ∈ U, (y₀ p).im = 0 → (∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ω, y.im = 0 → (G p σ y).im = 0) →
        ∀ τ ∈ Icc (0 : ℝ) 1, (u p τ).im = 0) := by
  let n : ℕ := Module.finrank ℂ P
  let e : P ≃L[ℂ] (Fin n → ℂ) := (Module.finBasis ℂ P).equivFunL
  let U' : Set (Fin n → ℂ) := e.symm ⁻¹' U
  let y' : (Fin n → ℂ) → ℂ := fun z => y₀ (e.symm z)
  let G' : (Fin n → ℂ) → ℝ → ℂ → ℂ := fun z s y => G (e.symm z) s y
  have hU'_open : IsOpen U' := hU.preimage e.symm.continuous
  have hy' : AnalyticOnNhd ℂ y' U' := by
    simpa [y', U', Function.comp_def] using
      (hy₀.compContinuousLinearMap (u := e.symm.toContinuousLinearMap))
  have hG'a : ∀ s ∈ Icc (0 : ℝ) 1,
      AnalyticOnNhd ℂ (fun x : (Fin n → ℂ) × ℂ => G' x.1 s x.2) (U' ×ˢ Ω) := by
    intro s hs
    let T : ((Fin n → ℂ) × ℂ) →L[ℂ] P × ℂ :=
      ContinuousLinearMap.prodMap e.symm.toContinuousLinearMap
        (ContinuousLinearMap.id ℂ ℂ)
    have h := (hGa s hs).compContinuousLinearMap (u := T)
    have hset : T ⁻¹' (U ×ˢ Ω) = U' ×ˢ Ω := by
      ext x
      rcases x with ⟨z, y⟩
      simp [U', T]
    rw [hset] at h
    simpa [G', T, ContinuousLinearMap.coe_prodMap, Function.comp_def] using h
  have hG'c : ContinuousOn
      (fun x : (Fin n → ℂ) × (ℝ × ℂ) => G' x.1 x.2.1 x.2.2)
      (U' ×ˢ (Icc 0 1 ×ˢ Ω)) := by
    have hmap : Continuous fun x : (Fin n → ℂ) × (ℝ × ℂ) => (e.symm x.1, x.2) :=
      (e.symm.continuous.comp continuous_fst).prodMk continuous_snd
    have hmaps : MapsTo (fun x : (Fin n → ℂ) × (ℝ × ℂ) => (e.symm x.1, x.2))
        (U' ×ˢ (Icc 0 1 ×ˢ Ω)) (U ×ˢ (Icc 0 1 ×ˢ Ω)) := by
      rintro ⟨z, s, y⟩ ⟨hz, hs, hy⟩
      exact ⟨hz, hs, hy⟩
    have hc := hGc.comp hmap.continuousOn hmaps
    simpa [G', Function.comp_def] using hc
  have hM_nonneg : ∀ z ∈ U', ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ M (e.symm z) s := by
    intro z hz s hs
    have hp : e.symm z ∈ U := by simpa [U'] using hz
    have hy : y' z ∈ Ω := hball (e.symm z) hp (by simp [y', Metric.mem_closedBall, hρ.le])
    exact (norm_nonneg _).trans (hM (e.symm z) hp s hs (y' z) hy)
  have hL_nonneg : ∀ z ∈ U', ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ L (e.symm z) s := by
    intro z hz s hs
    have hp : e.symm z ∈ U := by simpa [U'] using hz
    have hy₀Ω : y' z ∈ Ω := hball (e.symm z) hp (by simp [y', Metric.mem_closedBall, hρ.le])
    let y₁ : ℂ := y' z + (ρ / 2 : ℝ)
    have hy₁ball : y₁ ∈ Metric.closedBall (y' z) ρ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : y₁ - y' z = (ρ / 2 : ℝ) := by simp [y₁]
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have hy₁Ω : y₁ ∈ Ω := hball (e.symm z) hp hy₁ball
    have hdist : 0 < ‖y' z - y₁‖ := by
      have hdiff : y' z - y₁ = -((ρ / 2 : ℝ) : ℂ) := by simp [y₁]
      rw [hdiff, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      positivity
    have hbound := hL (e.symm z) hp s hs (y' z) hy₀Ω y₁ hy₁Ω
    by_contra hneg
    have hprod : L (e.symm z) s * ‖y' z - y₁‖ < 0 :=
      mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hdist
    linarith [norm_nonneg (G (e.symm z) s (y' z) - G (e.symm z) s y₁)]
  let iter : ℕ → (Fin n → ℂ) → ℝ → ℂ := fun k =>
    Nat.rec (motive := fun _ => (Fin n → ℂ) → ℝ → ℂ)
      (fun z _ => y' z)
      (fun _ prev z t => y' z + ∫ s in (0 : ℝ)..t, G' z s (prev z s)) k
  have iterSafe : ∀ k,
      (∀ z ∈ U', ∀ t ∈ Icc (0 : ℝ) 1, ‖iter k z t - y' z‖ ≤ ρ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun z => iter k z t) U') ∧
      ContinuousOn (fun x : (Fin n → ℂ) × ℝ => iter k x.1 x.2)
        (U' ×ˢ Icc (0 : ℝ) 1) := by
    intro k
    induction k with
    | zero =>
        refine ⟨?_, ?_, ?_⟩
        · intro z hz t ht
          simpa [iter] using hρ.le
        · intro t ht
          simpa [iter] using hy'
        · have hc := hy'.continuousOn.comp continuousOn_fst
            (by intro x (hx : x ∈ U' ×ˢ Icc (0 : ℝ) 1); exact hx.1)
          simpa [iter, Function.comp_def] using hc
    | succ k ih =>
        let F : ℝ → (Fin n → ℂ) → ℂ := fun s z => G' z s (iter k z s)
        have hF : Hilbert16.AdditivePrimitives.ParamAnalytic U' F 0 1 := by
          refine ⟨?_, ?_⟩
          · intro s hs
            have hstate : ∀ z ∈ U', iter k z s ∈ Ω := by
              intro z hz
              have hp : e.symm z ∈ U := by simpa [U'] using hz
              apply hball (e.symm z) hp
              rw [Metric.mem_closedBall, dist_eq_norm]
              exact ih.1 z hz s hs
            have hid : AnalyticOnNhd ℂ (fun z : Fin n → ℂ => z) U' := analyticOnNhd_id
            exact (hG'a s hs).comp₂ hid (ih.2.1 s hs) fun z hz =>
              ⟨hz, hstate z hz⟩
          · have hswap : Continuous fun x : ℝ × (Fin n → ℂ) => (x.2, x.1) :=
              continuous_snd.prodMk continuous_fst
            have hswapMaps : MapsTo (fun x : ℝ × (Fin n → ℂ) => (x.2, x.1))
                (Icc (0 : ℝ) 1 ×ˢ U') (U' ×ˢ Icc (0 : ℝ) 1) := by
              rintro ⟨s, z⟩ ⟨hs, hz⟩
              exact ⟨hz, hs⟩
            have hstateC : ContinuousOn (fun x : ℝ × (Fin n → ℂ) => iter k x.2 x.1)
                (Icc (0 : ℝ) 1 ×ˢ U') :=
              ih.2.2.comp hswap.continuousOn hswapMaps
            have hmapC : ContinuousOn
                (fun x : ℝ × (Fin n → ℂ) => (x.2, (x.1, iter k x.2 x.1)))
                (Icc (0 : ℝ) 1 ×ˢ U') :=
              continuousOn_snd.prodMk (continuousOn_fst.prodMk hstateC)
            have hmap : MapsTo
                (fun x : ℝ × (Fin n → ℂ) => (x.2, (x.1, iter k x.2 x.1)))
                (Icc (0 : ℝ) 1 ×ˢ U') (U' ×ˢ (Icc 0 1 ×ˢ Ω)) := by
              rintro ⟨s, z⟩ ⟨hs, hz⟩
              have hp : e.symm z ∈ U := by simpa [U'] using hz
              have hballz : iter k z s ∈ Metric.closedBall (y' z) ρ := by
                rw [Metric.mem_closedBall, dist_eq_norm]
                exact ih.1 z hz s hs
              exact ⟨hz, hs, hball (e.symm z) hp hballz⟩
            have hc := hG'c.comp hmapC hmap
            simpa [F, G', Function.comp_def] using hc
        refine ⟨?_, ?_, ?_⟩
        · intro z hz t ht
          have hp : e.symm z ∈ U := by simpa [U'] using hz
          have hMsmall : IntervalIntegrable (M (e.symm z)) volume 0 t := by
            apply (hMi (e.symm z) hp).1.mono_set
            rw [uIcc_of_le ht.1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
            exact Icc_subset_Icc (by norm_num) ht.2
          have hbound : ∀ᵐ s ∂volume, s ∈ Ioc 0 t →
              ‖F s z‖ ≤ M (e.symm z) s := by
            apply MeasureTheory.ae_of_all
            intro s hs
            have hs' : s ∈ Icc (0 : ℝ) 1 :=
              ⟨le_of_lt hs.1, hs.2.trans ht.2⟩
            have hy : iter k z s ∈ Ω := by
              apply hball (e.symm z) hp
              rw [Metric.mem_closedBall, dist_eq_norm]
              exact ih.1 z hz s hs'
            exact hM (e.symm z) hp s hs' (iter k z s) hy
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le ht.1 hbound hMsmall
          have hMtail : IntervalIntegrable (M (e.symm z)) volume t 1 := by
            apply (hMi (e.symm z) hp).1.mono_set
            rw [uIcc_of_le ht.2, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
            exact Icc_subset_Icc ht.1 le_rfl
          have htailNonneg : 0 ≤ ∫ s in t..1, M (e.symm z) s :=
            intervalIntegral.integral_nonneg ht.2 fun s hs =>
              hM_nonneg z hz s ⟨le_trans ht.1 hs.1, hs.2⟩
          have hsplit := intervalIntegral.integral_add_adjacent_intervals hMsmall hMtail
          have hiterEq : iter (k + 1) z t = y' z + ∫ s in (0 : ℝ)..t, F s z := by
            simp [iter, F]
          have hcancel : y' z + (∫ s in (0 : ℝ)..t, F s z) - y' z =
              ∫ s in (0 : ℝ)..t, F s z := by abel
          rw [hiterEq, hcancel]
          exact hnorm.trans (by linarith [(hMi (e.symm z) hp).2])
        · intro t ht
          have hInt := (hF.mono le_rfl ht.2).analyticOnNhd_integral hU'_open ht.1
          have hadd := hy'.add hInt
          convert hadd using 1
        · have hfullA := hF.analyticOnNhd_integral hU'_open (by norm_num)
          have hprim := hF.continuousOn_primitive (by norm_num : (0 : ℝ) ≤ 1)
          have hswap : Continuous fun x : (Fin n → ℂ) × ℝ => (x.2, x.1) :=
            continuous_snd.prodMk continuous_fst
          have hswapMaps : MapsTo (fun x : (Fin n → ℂ) × ℝ => (x.2, x.1))
              (U' ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ U') := by
            rintro ⟨z, t⟩ ⟨hz, ht⟩
            exact ⟨ht, hz⟩
          have hprim' := hprim.comp hswap.continuousOn hswapMaps
          have hyC : ContinuousOn (fun x : (Fin n → ℂ) × ℝ => y' x.1)
              (U' ×ˢ Icc (0 : ℝ) 1) :=
            hy'.continuousOn.comp continuousOn_fst
              (by intro x (hx : x ∈ U' ×ˢ Icc (0 : ℝ) 1); exact hx.1)
          have hfullC : ContinuousOn (fun x : (Fin n → ℂ) × ℝ => ∫ s in (0 : ℝ)..1, F s x.1)
              (U' ×ˢ Icc (0 : ℝ) 1) :=
            hfullA.continuousOn.comp continuousOn_fst
              (by intro x (hx : x ∈ U' ×ˢ Icc (0 : ℝ) 1); exact hx.1)
          have hsumC := (hyC.add hfullC).sub hprim'
          have heq : EqOn (fun x : (Fin n → ℂ) × ℝ => iter (k + 1) x.1 x.2)
              (fun x => y' x.1 + (∫ s in (0 : ℝ)..1, F s x.1) -
                (∫ s in x.2..1, F s x.1)) (U' ×ˢ Icc (0 : ℝ) 1) := by
            rintro ⟨z, t⟩ ⟨hz, ht⟩
            have hslice := hF.continuousOn_slice hz
            have h0t : ContinuousOn (fun s => F s z) (Icc (0 : ℝ) t) :=
              hslice.mono (Icc_subset_Icc (by norm_num) ht.2)
            have ht1 : ContinuousOn (fun s => F s z) (Icc t 1) :=
              hslice.mono (Icc_subset_Icc ht.1 le_rfl)
            have hInt0t : IntervalIntegrable (fun s => F s z) volume 0 t :=
              h0t.intervalIntegrable_of_Icc ht.1
            have hIntt1 : IntervalIntegrable (fun s => F s z) volume t 1 :=
              ht1.intervalIntegrable_of_Icc ht.2
            have hsplit := intervalIntegral.integral_add_adjacent_intervals hInt0t hIntt1
            have hIntEq : (∫ s in (0 : ℝ)..t, F s z) =
                (∫ s in (0 : ℝ)..1, F s z) - (∫ s in t..1, F s z) := by
              calc
                _ = (∫ s in (0 : ℝ)..t, F s z) + (∫ s in t..1, F s z) -
                    (∫ s in t..1, F s z) := by abel
                _ = _ := by rw [hsplit]
            change y' z + (∫ s in (0 : ℝ)..t, F s z) =
              y' z + (∫ s in (0 : ℝ)..1, F s z) - (∫ s in t..1, F s z)
            rw [hIntEq]
            abel
          have hsumC' : ContinuousOn
              (fun x : (Fin n → ℂ) × ℝ => y' x.1 + (∫ s in (0 : ℝ)..1, F s x.1) -
                (∫ s in x.2..1, F s x.1)) (U' ×ˢ Icc (0 : ℝ) 1) := by
            convert hsumC using 1
            ext x
            rfl
          exact hsumC'.congr fun x hx => heq hx
  have paramIter : ∀ k, Hilbert16.AdditivePrimitives.ParamAnalytic U'
      (fun s z => G' z s (iter k z s)) 0 1 := by
    intro k
    refine ⟨?_, ?_⟩
    · intro s hs
      have hstate : ∀ z ∈ U', iter k z s ∈ Ω := by
        intro z hz
        have hp : e.symm z ∈ U := by simpa [U'] using hz
        apply hball (e.symm z) hp
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (iterSafe k).1 z hz s hs
      have hid : AnalyticOnNhd ℂ (fun z : Fin n → ℂ => z) U' := analyticOnNhd_id
      exact (hG'a s hs).comp₂ hid ((iterSafe k).2.1 s hs) fun z hz =>
        ⟨hz, hstate z hz⟩
    · have hswap : Continuous fun x : ℝ × (Fin n → ℂ) => (x.2, x.1) :=
        continuous_snd.prodMk continuous_fst
      have hswapMaps : MapsTo (fun x : ℝ × (Fin n → ℂ) => (x.2, x.1))
          (Icc (0 : ℝ) 1 ×ˢ U') (U' ×ˢ Icc (0 : ℝ) 1) := by
        rintro ⟨s, z⟩ ⟨hs, hz⟩
        exact ⟨hz, hs⟩
      have hstateC : ContinuousOn (fun x : ℝ × (Fin n → ℂ) => iter k x.2 x.1)
          (Icc (0 : ℝ) 1 ×ˢ U') :=
        (iterSafe k).2.2.comp hswap.continuousOn hswapMaps
      have hmapC : ContinuousOn
          (fun x : ℝ × (Fin n → ℂ) => (x.2, (x.1, iter k x.2 x.1)))
          (Icc (0 : ℝ) 1 ×ˢ U') :=
        continuousOn_snd.prodMk (continuousOn_fst.prodMk hstateC)
      have hmap : MapsTo
          (fun x : ℝ × (Fin n → ℂ) => (x.2, (x.1, iter k x.2 x.1)))
          (Icc (0 : ℝ) 1 ×ˢ U') (U' ×ˢ (Icc 0 1 ×ˢ Ω)) := by
        rintro ⟨s, z⟩ ⟨hs, hz⟩
        have hp : e.symm z ∈ U := by simpa [U'] using hz
        have hballz : iter k z s ∈ Metric.closedBall (y' z) ρ := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact (iterSafe k).1 z hz s hs
        exact ⟨hz, hs, hball (e.symm z) hp hballz⟩
      have hc := hG'c.comp hmapC hmap
      simpa [G', Function.comp_def] using hc
  have iterDiff : ∀ k, ∀ z ∈ U', ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iter (k + 1) z t - iter k z t‖ ≤ ρ / 2 ^ k := by
    intro k
    induction k with
    | zero =>
        intro z hz t ht
        have h := (iterSafe 1).1 z hz t ht
        simpa [iter] using h
    | succ k ih =>
        intro z hz t ht
        have hp : e.symm z ∈ U := by simpa [U'] using hz
        let c : ℝ := ρ / 2 ^ k
        have hc : 0 ≤ c := by positivity
        have hLint : IntervalIntegrable (L (e.symm z)) volume 0 1 :=
          (hLi (e.symm z) hp).1
        have hLintSmall : IntervalIntegrable (L (e.symm z)) volume 0 t := by
          apply hLint.mono_set
          rw [uIcc_of_le ht.1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          exact Icc_subset_Icc (by norm_num) ht.2
        have hLintTail : IntervalIntegrable (L (e.symm z)) volume t 1 := by
          apply hLint.mono_set
          rw [uIcc_of_le ht.2, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          exact Icc_subset_Icc ht.1 le_rfl
        have hLtailNonneg : 0 ≤ ∫ s in t..1, L (e.symm z) s :=
          intervalIntegral.integral_nonneg ht.2 fun s hs =>
            hL_nonneg z hz s ⟨le_trans ht.1 hs.1, hs.2⟩
        have hLsplit := intervalIntegral.integral_add_adjacent_intervals hLintSmall hLintTail
        have hLsmall : ∫ s in (0 : ℝ)..t, L (e.symm z) s ≤ 1 / 2 := by
          linarith [(hLi (e.symm z) hp).2]
        let D : ℝ → (Fin n → ℂ) → ℂ := fun s w =>
          G' w s (iter (k + 1) w s) - G' w s (iter k w s)
        have hDsmall : IntervalIntegrable (fun s => G' z s (iter (k + 1) z s)) volume 0 t := by
          have hcont := (paramIter (k + 1)).continuousOn_slice hz
          exact (hcont.mono (Icc_subset_Icc (by norm_num) ht.2)).intervalIntegrable_of_Icc ht.1
        have hDprev : IntervalIntegrable (fun s => G' z s (iter k z s)) volume 0 t := by
          have hcont := (paramIter k).continuousOn_slice hz
          exact (hcont.mono (Icc_subset_Icc (by norm_num) ht.2)).intervalIntegrable_of_Icc ht.1
        have hstep : iter (k + 2) z t - iter (k + 1) z t =
            ∫ s in (0 : ℝ)..t, D s z := by
          have hnext : iter (k + 2) z t = y' z +
              ∫ s in (0 : ℝ)..t, G' z s (iter (k + 1) z s) := by
            simp [iter]
          have hprev : iter (k + 1) z t = y' z +
              ∫ s in (0 : ℝ)..t, G' z s (iter k z s) := by
            simp [iter]
          calc
            _ = (∫ s in (0 : ℝ)..t, G' z s (iter (k + 1) z s)) -
                (∫ s in (0 : ℝ)..t, G' z s (iter k z s)) := by rw [hnext, hprev]; abel
            _ = ∫ s in (0 : ℝ)..t,
                (G' z s (iter (k + 1) z s) - G' z s (iter k z s)) := by
                  rw [intervalIntegral.integral_sub hDsmall hDprev]
            _ = _ := by rfl
        have hweight : IntervalIntegrable (fun s => L (e.symm z) s * c) volume 0 t :=
          hLintSmall.mul_const c
        have hbound : ∀ᵐ s ∂volume, s ∈ Ioc 0 t → ‖D s z‖ ≤ L (e.symm z) s * c := by
          apply MeasureTheory.ae_of_all
          intro s hs
          have hs' : s ∈ Icc (0 : ℝ) 1 :=
            ⟨le_of_lt hs.1, hs.2.trans ht.2⟩
          have hpnext : iter (k + 1) z s ∈ Ω := by
            apply hball (e.symm z) hp
            rw [Metric.mem_closedBall, dist_eq_norm]
            exact (iterSafe (k + 1)).1 z hz s hs'
          have hpprev : iter k z s ∈ Ω := by
            apply hball (e.symm z) hp
            rw [Metric.mem_closedBall, dist_eq_norm]
            exact (iterSafe k).1 z hz s hs'
          have hLip := hL (e.symm z) hp s hs' (iter (k + 1) z s) hpnext
            (iter k z s) hpprev
          have hdiff := ih z hz s hs'
          have hpos := hL_nonneg z hz s hs'
          simpa [D, c] using le_trans hLip (mul_le_mul_of_nonneg_left hdiff hpos)
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le ht.1 hbound hweight
        have hweightEq : (∫ s in (0 : ℝ)..t, L (e.symm z) s * c) =
            (∫ s in (0 : ℝ)..t, L (e.symm z) s) * c := by
          rw [intervalIntegral.integral_mul_const]
        have hboundInt : (∫ s in (0 : ℝ)..t, L (e.symm z) s * c) ≤ (1 / 2) * c := by
          rw [hweightEq]
          exact mul_le_mul_of_nonneg_right hLsmall hc
        rw [hstep]
        calc
          ‖∫ s in (0 : ℝ)..t, D s z‖ ≤ ∫ s in (0 : ℝ)..t, L (e.symm z) s * c := hnorm
          _ ≤ (1 / 2) * c := hboundInt
          _ = ρ / 2 ^ (k + 1) := by dsimp [c]; ring
  let D : Set ((Fin n → ℂ) × ℝ) := U' ×ˢ Icc (0 : ℝ) 1
  let iterInc : ℕ → (Fin n → ℂ) × ℝ → ℂ := fun k x =>
    iter (k + 1) x.1 x.2 - iter k x.1 x.2
  let major : ℕ → ℝ := fun k => ρ * (1 / 2) ^ k
  have hmajor : Summable major := by
    simpa [major] using summable_geometric_two.mul_left ρ
  have hincBound : ∀ k x, x ∈ D → ‖iterInc k x‖ ≤ major k := by
    intro k x hx
    rcases hx with ⟨hz, ht⟩
    simpa [iterInc, major, div_eq_mul_inv, one_div, inv_pow] using
      iterDiff k x.1 hz x.2 ht
  have hseries := tendstoUniformlyOn_tsum_nat hmajor hincBound
  let uCoord : (Fin n → ℂ) × ℝ → ℂ := fun x =>
    y' x.1 + ∑' k, iterInc k x
  have htelescope : ∀ N z t,
      (∑ k ∈ Finset.range N, iterInc k (z, t)) = iter N z t - y' z := by
    intro N
    induction N with
    | zero =>
        intro z t
        simp [iterInc, iter]
    | succ N ih =>
        intro z t
        rw [Finset.sum_range_succ, ih z t]
        simp only [iterInc]
        abel
  have hUniform : TendstoUniformlyOn (fun N x => iter N x.1 x.2) uCoord
      atTop D := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hseries ε hε] with N hN x hx
    have htel : iter N x.1 x.2 =
        y' x.1 + ∑ k ∈ Finset.range N, iterInc k (x.1, x.2) := by
      calc
        iter N x.1 x.2 = (iter N x.1 x.2 - y' x.1) + y' x.1 := by abel
        _ = (∑ k ∈ Finset.range N, iterInc k (x.1, x.2)) + y' x.1 := by
          rw [← htelescope N x.1 x.2]
        _ = _ := by ac_rfl
    simpa [uCoord, htel, dist_add_left] using hN x hx
  have hCoordCont : ContinuousOn uCoord D :=
    hUniform.continuousOn (Filter.Frequently.of_forall fun k => (iterSafe k).2.2)
  have hCoordAnalytic : ∀ t ∈ Icc (0 : ℝ) 1,
      AnalyticOnNhd ℂ (fun z => uCoord (z, t)) U' := by
    intro t ht
    have hslice := hUniform.comp fun z : Fin n → ℂ => (z, t)
    have hpre : (fun z : Fin n → ℂ => (z, t)) ⁻¹' D = U' := by
      ext z
      simp [D, ht]
    rw [hpre] at hslice
    exact analyticOnNhd_of_tendstoUniformlyOn_cauchy hU'_open
      (fun k => (iterSafe k).2.1 t ht) hslice
  have hCoordBound : ∀ z ∈ U', ∀ t ∈ Icc (0 : ℝ) 1,
      ‖uCoord (z, t) - y' z‖ ≤ ρ := by
    intro z hz t ht
    have htend : Tendsto (fun k => iter k z t) atTop (nhds (uCoord (z, t))) := by
      simpa using hUniform.tendsto_at (x := (z, t)) (show (z, t) ∈ D from ⟨hz, ht⟩)
    have hclosed : IsClosed (Metric.closedBall (y' z) ρ) := Metric.isClosed_closedBall
    have hmem : ∀ k, iter k z t ∈ Metric.closedBall (y' z) ρ := by
      intro k
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (iterSafe k).1 z hz t ht
    have hlim : uCoord (z, t) ∈ Metric.closedBall (y' z) ρ :=
      hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hmem)
    simpa [Metric.mem_closedBall, dist_eq_norm] using hlim
  let u : P → ℝ → ℂ := fun p t => uCoord (e p, t)
  have huAnalytic : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun p => u p t) U := by
    intro t ht
    have h := (hCoordAnalytic t ht).compContinuousLinearMap (u := e.toContinuousLinearMap)
    simpa [u, U', Function.comp_def] using h
  have huContinuous : ContinuousOn (fun x : P × ℝ => u x.1 x.2) (U ×ˢ Icc (0 : ℝ) 1) := by
    have hmap : Continuous fun x : P × ℝ => (e x.1, x.2) :=
      (e.continuous.comp continuous_fst).prodMk continuous_snd
    have hmaps : MapsTo (fun x : P × ℝ => (e x.1, x.2))
        (U ×ˢ Icc (0 : ℝ) 1) D := by
      rintro ⟨p, t⟩ ⟨hp, ht⟩
      exact ⟨by simpa [D, U'] using hp, ht⟩
    have hc := hCoordCont.comp hmap.continuousOn hmaps
    simpa [u, Function.comp_def] using hc
  have huBound : ∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ‖u p t - y₀ p‖ ≤ ρ := by
    intro p hp t ht
    have hp' : e p ∈ U' := by simpa [U']
    simpa [u, y'] using hCoordBound (e p) hp' t ht
  have hLIntegralBound : ∀ z ∈ U', ∀ t ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (L (e.symm z)) volume 0 t ∧
        ∫ s in (0 : ℝ)..t, L (e.symm z) s ≤ 1 / 2 := by
    intro z hz t ht
    have hp : e.symm z ∈ U := by simpa [U'] using hz
    have hLint := (hLi (e.symm z) hp).1
    have hsmall : IntervalIntegrable (L (e.symm z)) volume 0 t := by
      apply hLint.mono_set
      rw [uIcc_of_le ht.1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc (by norm_num) ht.2
    have htail : IntervalIntegrable (L (e.symm z)) volume t 1 := by
      apply hLint.mono_set
      rw [uIcc_of_le ht.2, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc ht.1 le_rfl
    have htailNonneg : 0 ≤ ∫ s in t..1, L (e.symm z) s :=
      intervalIntegral.integral_nonneg ht.2 fun s hs =>
        hL_nonneg z hz s ⟨le_trans ht.1 hs.1, hs.2⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hsmall htail
    exact ⟨hsmall, by linarith [(hLi (e.symm z) hp).2]⟩
  have hCoordIntegralEq : ∀ z ∈ U', ∀ t ∈ Icc (0 : ℝ) 1,
      uCoord (z, t) = y' z + ∫ s in (0 : ℝ)..t, G' z s (uCoord (z, s)) := by
    intro z hz t ht
    have hp : e.symm z ∈ U := by simpa [U'] using hz
    have hlimitState : ∀ s ∈ Icc (0 : ℝ) 1, uCoord (z, s) ∈ Ω := by
      intro s hs
      apply hball (e.symm z) hp
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hCoordBound z hz s hs
    have hsliceU : ContinuousOn (fun s => uCoord (z, s)) (Icc (0 : ℝ) 1) := by
      have hmap : ContinuousOn (fun s : ℝ => (z, s)) (Icc (0 : ℝ) 1) :=
        continuousOn_const.prodMk continuousOn_id
      have hmaps : MapsTo (fun s : ℝ => (z, s)) (Icc (0 : ℝ) 1) D := by
        intro s hs
        exact ⟨hz, hs⟩
      exact hCoordCont.comp hmap hmaps
    have hGlimC : ContinuousOn (fun s => G' z s (uCoord (z, s))) (Icc (0 : ℝ) 1) := by
      have hmap : ContinuousOn (fun s : ℝ => (z, (s, uCoord (z, s)))) (Icc 0 1) :=
        continuousOn_const.prodMk (continuousOn_id.prodMk hsliceU)
      have hmaps : MapsTo (fun s : ℝ => (z, (s, uCoord (z, s)))) (Icc 0 1)
          (U' ×ˢ (Icc 0 1 ×ˢ Ω)) := by
        intro s hs
        exact ⟨hz, hs, hlimitState s hs⟩
      have hc := hG'c.comp hmap hmaps
      simpa [Function.comp_def] using hc
    have hGlimInt : IntervalIntegrable (fun s => G' z s (uCoord (z, s))) volume 0 t := by
      exact (hGlimC.mono (Icc_subset_Icc (by norm_num) ht.2)).intervalIntegrable_of_Icc ht.1
    let gLimit : ℝ → ℂ := fun s => G' z s (uCoord (z, s))
    have hErrTendsto : Tendsto (fun N => ∫ s in (0 : ℝ)..t,
        (G' z s (iter N z s) - gLimit s)) atTop (nhds 0) := by
      apply (tendsto_iff_norm_sub_tendsto_zero).2
      apply Metric.tendsto_nhds.2
      intro ε hε
      have huniform := (Metric.tendstoUniformlyOn_iff.mp hUniform) ε hε
      filter_upwards [huniform] with N hN
      have hweight : IntervalIntegrable (fun s => L (e.symm z) s * ε) volume 0 t :=
        (hLIntegralBound z hz t ht).1.mul_const ε
      have hbound : ∀ᵐ s ∂volume, s ∈ Ioc 0 t →
          ‖G' z s (iter N z s) - gLimit s‖ ≤ L (e.symm z) s * ε := by
        apply MeasureTheory.ae_of_all
        intro s hs
        have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hs.1, hs.2.trans ht.2⟩
        have hstateN : iter N z s ∈ Ω := by
          apply hball (e.symm z) hp
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact (iterSafe N).1 z hz s hs'
        have hstateLimit : uCoord (z, s) ∈ Ω := hlimitState s hs'
        have hdist : ‖iter N z s - uCoord (z, s)‖ < ε := by
          have h := hN (z, s) ⟨hz, hs'⟩
          simpa [dist_eq_norm, norm_sub_rev] using h
        have hLip := hL (e.symm z) hp s hs' (iter N z s) hstateN (uCoord (z, s)) hstateLimit
        exact le_trans hLip (mul_le_mul_of_nonneg_left hdist.le (hL_nonneg z hz s hs'))
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le ht.1 hbound hweight
      have hweightEq : (∫ s in (0 : ℝ)..t, L (e.symm z) s * ε) =
          (∫ s in (0 : ℝ)..t, L (e.symm z) s) * ε := by
        rw [intervalIntegral.integral_mul_const]
      have hnormBound : ‖(∫ s in (0 : ℝ)..t,
          (G' z s (iter N z s) - gLimit s)) - 0‖ ≤ ε / 2 := by
        rw [sub_zero]
        calc
          _ ≤ ∫ s in (0 : ℝ)..t, L (e.symm z) s * ε := hnorm
          _ = (∫ s in (0 : ℝ)..t, L (e.symm z) s) * ε := hweightEq
          _ ≤ (1 / 2) * ε :=
            mul_le_mul_of_nonneg_right (hLIntegralBound z hz t ht).2 hε.le
          _ = ε / 2 := by ring
      have hstrict : ε / 2 < ε := by linarith
      simpa [dist_eq_norm] using lt_of_le_of_lt hnormBound hstrict
    have hgnInt : ∀ N, IntervalIntegrable (fun s => G' z s (iter N z s)) volume 0 t := by
      intro N
      have hc := (paramIter N).continuousOn_slice hz
      exact (hc.mono (Icc_subset_Icc (by norm_num) ht.2)).intervalIntegrable_of_Icc ht.1
    have hErrAdd : Tendsto (fun N =>
        (∫ s in (0 : ℝ)..t, (G' z s (iter N z s) - gLimit s)) +
          ∫ s in (0 : ℝ)..t, gLimit s)
        atTop (nhds (∫ s in (0 : ℝ)..t, gLimit s)) := by
      simpa [zero_add] using hErrTendsto.add_const (∫ s in (0 : ℝ)..t, gLimit s)
    have hIntegralTendsto : Tendsto (fun N => ∫ s in (0 : ℝ)..t, G' z s (iter N z s))
        atTop (nhds (∫ s in (0 : ℝ)..t, gLimit s)) := by
      have hfun : (fun N => ∫ s in (0 : ℝ)..t, G' z s (iter N z s)) =
          fun N => (∫ s in (0 : ℝ)..t, (G' z s (iter N z s) - gLimit s)) +
            ∫ s in (0 : ℝ)..t, gLimit s := by
        funext N
        have hsub := intervalIntegral.integral_sub (hgnInt N) hGlimInt
        rw [hsub]
        abel
      rw [hfun]
      exact hErrAdd
    have hiterTendsto : Tendsto (fun N => iter N z t) atTop (nhds (uCoord (z, t))) := by
      simpa using hUniform.tendsto_at (x := (z, t)) (show (z, t) ∈ D from ⟨hz, ht⟩)
    have hnextIndex : Tendsto (fun N : ℕ => N + 1) atTop atTop := tendsto_add_atTop_nat 1
    have hiterNext := hiterTendsto.comp hnextIndex
    have hrec : ∀ N, iter (N + 1) z t = y' z +
        ∫ s in (0 : ℝ)..t, G' z s (iter N z s) := by
      intro N
      simp [iter]
    have hrecFun : (fun N => iter (N + 1) z t) =
        fun N => y' z + ∫ s in (0 : ℝ)..t, G' z s (iter N z s) := by
      funext N
      exact hrec N
    have hiterNext' : Tendsto (fun N => iter (N + 1) z t) atTop (nhds (uCoord (z, t))) := by
      simpa only [Function.comp_def] using hiterNext
    rw [hrecFun] at hiterNext'
    have hlimitInt := hIntegralTendsto.const_add (y' z)
    exact tendsto_nhds_unique hiterNext' hlimitInt
  have iterReal : ∀ k, ∀ z ∈ U', (y' z).im = 0 →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ω, y.im = 0 → (G' z s y).im = 0) →
      ∀ t ∈ Icc (0 : ℝ) 1, (iter k z t).im = 0 := by
    intro k
    induction k with
    | zero =>
        intro z hz hy hreal t ht
        simpa [iter] using hy
    | succ k ih =>
        intro z hz hy hreal t ht
        have hIntReal : (∫ s in (0 : ℝ)..t, G' z s (iter k z s)).im = 0 := by
          have hEq : EqOn (fun s => G' z s (iter k z s))
              (fun s => ((G' z s (iter k z s)).re : ℂ)) (uIcc (0 : ℝ) t) := by
            intro s hs
            have hs' : s ∈ Icc (0 : ℝ) 1 := by
              rw [uIcc_of_le ht.1] at hs
              exact ⟨hs.1, hs.2.trans ht.2⟩
            have hp : e.symm z ∈ U := by simpa [U'] using hz
            have hstate : iter k z s ∈ Ω := by
              apply hball (e.symm z) hp
              rw [Metric.mem_closedBall, dist_eq_norm]
              exact (iterSafe k).1 z hz s hs'
            have him := hreal s hs' (iter k z s) hstate (ih z hz hy hreal s hs')
            apply Complex.ext
            · rfl
            · simpa [him]
          have hIntEq : (∫ s in (0 : ℝ)..t, G' z s (iter k z s)) =
              (↑(∫ s in (0 : ℝ)..t, (G' z s (iter k z s)).re) : ℂ) := by
            calc
              _ = ∫ s in (0 : ℝ)..t, ((G' z s (iter k z s)).re : ℂ) :=
                intervalIntegral.integral_congr hEq
              _ = _ := intervalIntegral.integral_ofReal
          rw [hIntEq]
          simp
        have hstep : iter (k + 1) z t = y' z +
            ∫ s in (0 : ℝ)..t, G' z s (iter k z s) := by
          simp [iter]
        rw [hstep]
        simp [hy, hIntReal]
  have huReal : ∀ p ∈ U, (y₀ p).im = 0 →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ω, y.im = 0 → (G p s y).im = 0) →
      ∀ t ∈ Icc (0 : ℝ) 1, (u p t).im = 0 := by
    intro p hp hy₀Real hGreal t ht
    have hz : e p ∈ U' := by simpa [U']
    have hyReal : (y' (e p)).im = 0 := by simpa [y'] using hy₀Real
    have hGreal' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ω, y.im = 0 →
        (G' (e p) s y).im = 0 := by
      intro s hs y hy
      simpa [G'] using hGreal s hs y hy
    have htend : Tendsto (fun k => iter k (e p) t) atTop (nhds (uCoord (e p, t))) := by
      simpa using hUniform.tendsto_at (x := (e p, t)) (show (e p, t) ∈ D from ⟨hz, ht⟩)
    have himTendsto : Tendsto (fun k => (iter k (e p) t).im) atTop
        (nhds (uCoord (e p, t)).im) :=
      (Complex.continuous_im.tendsto (uCoord (e p, t))).comp htend
    have himMem : ∀ k, (iter k (e p) t).im ∈ ({0} : Set ℝ) := by
      intro k
      simp [iterReal k (e p) hz hyReal hGreal' t ht]
    have himLim := isClosed_singleton.mem_of_tendsto himTendsto
      (Filter.Eventually.of_forall himMem)
    simpa [u] using himLim
  refine ⟨u, huAnalytic, huContinuous, ?_, huReal⟩
  intro p hp t ht
  have hp' : e p ∈ U' := by simpa [U']
  refine ⟨huBound p hp t ht, ?_⟩
  simpa [u, y', G'] using hCoordIntegralEq (e p) hp' t ht

end Hilbert16.OneRateLayers
