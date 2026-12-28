import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.Pending.AnalyticVolterra
import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
/-!
# Volterra equations with a stable propagator and analytic parameters
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter MeasureTheory

private lemma propagator_factor (lam : ℂ) (t s : ℝ) :
    Complex.exp (-(lam * (t - s))) =
      Complex.exp (-(lam * t)) * Complex.exp (lam * s) := by
  have hlin : lam * (t - s) = lam * t - lam * s := by
    ring
  rw [hlin]
  have hsum : -(lam * t - lam * s) = -(lam * t) + lam * s := by
    abel
  rw [hsum, Complex.exp_add]

private lemma norm_propagator_le {lam : ℂ} (hlam : 0 ≤ lam.re) {t s : ℝ} (hs : s ≤ t) :
    ‖Complex.exp (-(lam * (t - s)))‖ ≤ 1 := by
  rw [Complex.norm_exp, Complex.neg_re, ← Complex.ofReal_sub, Complex.re_mul_ofReal,
    ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg hlam (sub_nonneg.mpr hs)))

private lemma norm_mul_propagator_le {lam : ℂ} (hlam : 0 ≤ lam.re) {t s : ℝ} (hs : s ≤ t)
    (v : ℂ) : ‖Complex.exp (-(lam * (t - s))) * v‖ ≤ ‖v‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg v) (norm_propagator_le hlam hs)

private lemma integral_mul_propagator (lam : ℂ) (t : ℝ) (f : ℝ → ℂ) :
    Complex.exp (-(lam * t)) * ∫ s in (0 : ℝ)..t, Complex.exp (lam * s) * f s =
      ∫ s in (0 : ℝ)..t, Complex.exp (-(lam * (t - s))) * f s := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [← mul_assoc, ← propagator_factor lam t s]

private lemma sub_integral_propagator {lam : ℂ} {t : ℝ} {f g : ℝ → ℂ}
    (hf : IntervalIntegrable (fun s => Complex.exp (lam * s) * f s) volume 0 t)
    (hg : IntervalIntegrable (fun s => Complex.exp (lam * s) * g s) volume 0 t) :
    Complex.exp (-(lam * t)) * (∫ s in (0 : ℝ)..t, Complex.exp (lam * s) * f s) -
        Complex.exp (-(lam * t)) * (∫ s in (0 : ℝ)..t, Complex.exp (lam * s) * g s) =
      ∫ s in (0 : ℝ)..t, Complex.exp (-(lam * (t - s))) * (f s - g s) := by
  rw [← mul_sub, ← intervalIntegral.integral_sub hf hg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [← mul_sub, ← mul_assoc, ← propagator_factor lam t s]

private lemma im_exp_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : (Complex.exp z).im = 0 := by
  have hz' : z = (z.re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa [Complex.ofReal_im] using hz
  rw [hz']
  exact Complex.exp_ofReal_im z.re

private lemma im_exp_real_mul {lam : ℂ} (hlam : lam.im = 0) (t : ℝ) :
    (Complex.exp (lam * t)).im = 0 := by
  apply im_exp_of_im_eq_zero
  rw [Complex.im_mul_ofReal, hlam, zero_mul]

private lemma im_exp_neg_real_mul {lam : ℂ} (hlam : lam.im = 0) (t : ℝ) :
    (Complex.exp (-(lam * t))).im = 0 := by
  apply im_exp_of_im_eq_zero
  rw [Complex.neg_im, Complex.im_mul_ofReal, hlam, zero_mul, neg_zero]

private lemma im_mul_eq_zero_of_im_eq_zero {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) :
    (a * b).im = 0 := by
  simp [Complex.mul_im, ha, hb]

private lemma im_add_eq_zero_of_im_eq_zero {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) :
    (a + b).im = 0 := by
  simp [Complex.add_im, ha, hb]

/- Proof sketch. Adapt the proof of `Hilbert16.OneRateLayers.exists_analytic_volterra` (`OneRateLayers/Pending/AnalyticVolterra.lean`),
which is the case `lam = 0`. Picard iterates `u 0 p τ = e^{-lam p τ} y₀ p`,
`u (k+1) p τ = e^{-lam p τ} y₀ p + e^{-lam p τ} ∫ σ in 0..τ, e^{lam p σ} G p σ (u k p σ)`; the kernel factors as
`e^{-lam(τ - σ)} = e^{-lam τ} e^{lam σ}`, so each iterate is an analytic-in-`p`, jointly continuous factor times the primitive of
an integrand that does not depend on `τ` (the same `ParamAnalytic` lemmas as in the template apply to the integrand
`σ ↦ e^{lam p σ} G p σ (u k p σ)`). For `0 ≤ σ ≤ τ`, `‖e^{-lam p (τ - σ)}‖ = e^{-(τ - σ) Re lam p} ≤ 1` (`hlamre`), hence
`‖u (k+1) p τ - e^{-lam p τ} y₀ p‖ ≤ ∫ M ≤ ρ` (states stay in `Ω` by `hball`) and
`‖u (k+2) p τ - u (k+1) p τ‖ ≤ ∫₀^τ L p σ ‖u (k+1) p σ - u k p σ‖ ≤ (1/2) sup`, so the iterates converge uniformly on
`U ×ˢ Icc 0 1`; the limit is analytic in `p` (uniform limits, as in the template), continuous, within `ρ` of the free
evolution, and satisfies the integral equation. Real case: if `lam p`, `y₀ p` are real and `G` is real on real states,
every iterate is real. -/
open Hilbert16.AdditivePrimitives
open scoped BigOperators

set_option maxHeartbeats 40000000 in
/-- Analytic dependence on parameters of the solution of a Volterra equation with the stable propagator
`e^{-lam (τ - σ)}`, `Re lam ≥ 0`, whose integrand is integrably bounded and integrably Lipschitz with total Lipschitz
mass at most `1/2`. -/
theorem exists_analytic_propagated_volterra {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] {U : Set P} (hU : IsOpen U) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {y₀ : P → ℂ} (hy₀ : AnalyticOnNhd ℂ y₀ U) {lam : P → ℂ} (hlam : AnalyticOnNhd ℂ lam U)
    (hlamre : ∀ p ∈ U, 0 ≤ (lam p).re) {G : P → ℝ → ℂ → ℂ}
    (hGa : ∀ σ ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun x : P × ℂ => G x.1 σ x.2) (U ×ˢ Ω))
    (hGc : ContinuousOn (fun x : P × ℝ × ℂ => G x.1 x.2.1 x.2.2) (U ×ˢ (Icc 0 1 ×ˢ Ω)))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ p ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, Metric.closedBall (Complex.exp (-(lam p * τ)) * y₀ p) ρ ⊆ Ω)
    {M L : P → ℝ → ℝ}
    (hM : ∀ p ∈ U, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ω, ‖G p σ y‖ ≤ M p σ)
    (hL : ∀ p ∈ U, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ω, ∀ y' ∈ Ω,
      ‖G p σ y - G p σ y'‖ ≤ L p σ * ‖y - y'‖)
    (hMi : ∀ p ∈ U, IntervalIntegrable (M p) volume 0 1 ∧ ∫ σ in (0 : ℝ)..1, M p σ ≤ ρ)
    (hLi : ∀ p ∈ U, IntervalIntegrable (L p) volume 0 1 ∧ ∫ σ in (0 : ℝ)..1, L p σ ≤ 1 / 2) :
    ∃ u : P → ℝ → ℂ,
      (∀ τ ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun p => u p τ) U) ∧
      ContinuousOn (fun x : P × ℝ => u x.1 x.2) (U ×ˢ Icc 0 1) ∧
      (∀ p ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, ‖u p τ - Complex.exp (-(lam p * τ)) * y₀ p‖ ≤ ρ ∧
        u p τ = Complex.exp (-(lam p * τ)) * y₀ p +
          ∫ σ in (0 : ℝ)..τ, Complex.exp (-(lam p * (τ - σ))) * G p σ (u p σ)) ∧
      (∀ p ∈ U, (lam p).im = 0 → (y₀ p).im = 0 →
        (∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ω, y.im = 0 → (G p σ y).im = 0) →
        ∀ τ ∈ Icc (0 : ℝ) 1, (u p τ).im = 0) := by
  let n : ℕ := Module.finrank ℂ P
  let e : P ≃L[ℂ] (Fin n → ℂ) := (Module.finBasis ℂ P).equivFunL
  let U' : Set (Fin n → ℂ) := e.symm ⁻¹' U
  let y' : (Fin n → ℂ) → ℂ := fun z => y₀ (e.symm z)
  let lam' : (Fin n → ℂ) → ℂ := fun z => lam (e.symm z)
  let G' : (Fin n → ℂ) → ℝ → ℂ → ℂ := fun z s y => G (e.symm z) s y
  let free : (Fin n → ℂ) → ℝ → ℂ := fun z t => Complex.exp (-(lam' z * t)) * y' z
  have hU'_open : IsOpen U' := hU.preimage e.symm.continuous
  have hy' : AnalyticOnNhd ℂ y' U' := by
    simpa [y', U', Function.comp_def] using
      (hy₀.compContinuousLinearMap (u := e.symm.toContinuousLinearMap))
  have hlam'A : AnalyticOnNhd ℂ lam' U' := by
    simpa [lam', U', Function.comp_def] using
      (hlam.compContinuousLinearMap (u := e.symm.toContinuousLinearMap))
  have hlam're : ∀ z ∈ U', 0 ≤ (lam' z).re := by
    intro z hz
    exact hlamre (e.symm z) (by simpa [U'] using hz)
  have hG'a : ∀ s ∈ Icc (0 : ℝ) 1,
      AnalyticOnNhd ℂ (fun x : (Fin n → ℂ) × ℂ => G' x.1 s x.2) (U' ×ˢ Ω) := by
    intro s hs
    let T : ((Fin n → ℂ) × ℂ) →L[ℂ] P × ℂ :=
      ContinuousLinearMap.prodMap e.symm.toContinuousLinearMap (ContinuousLinearMap.id ℂ ℂ)
    have h := (hGa s hs).compContinuousLinearMap (u := T)
    have hset : T ⁻¹' (U ×ˢ Ω) = U' ×ˢ Ω := by
      ext x
      rcases x with ⟨z, y⟩
      simp [U', T]
    rw [hset] at h
    simpa [G', T, ContinuousLinearMap.coe_prodMap, Function.comp_def] using h
  have hG'c : ContinuousOn (fun x : (Fin n → ℂ) × (ℝ × ℂ) => G' x.1 x.2.1 x.2.2)
      (U' ×ˢ (Icc 0 1 ×ˢ Ω)) := by
    have hmap : Continuous fun x : (Fin n → ℂ) × (ℝ × ℂ) => (e.symm x.1, x.2) :=
      (e.symm.continuous.comp continuous_fst).prodMk continuous_snd
    have hmaps : MapsTo (fun x : (Fin n → ℂ) × (ℝ × ℂ) => (e.symm x.1, x.2))
        (U' ×ˢ (Icc 0 1 ×ˢ Ω)) (U ×ˢ (Icc 0 1 ×ˢ Ω)) := by
      rintro ⟨z, s, y⟩ ⟨hz, hs, hy⟩
      exact ⟨hz, hs, hy⟩
    have hc := hGc.comp hmap.continuousOn hmaps
    simpa [G', Function.comp_def] using hc
  have free_eq (z : Fin n → ℂ) (s : ℝ) :
      free z s = Complex.exp (-(lam (e.symm z) * s)) * y₀ (e.symm z) := by
    rfl
  have hfreeΩ : ∀ z ∈ U', ∀ s ∈ Icc (0 : ℝ) 1, free z s ∈ Ω := by
    intro z hz s hs
    have hp : e.symm z ∈ U := by simpa [U'] using hz
    apply hball (e.symm z) hp s hs
    rw [← free_eq z s]
    exact Metric.mem_closedBall_self hρ.le
  have hM_nonneg : ∀ z ∈ U', ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ M (e.symm z) s := by
    intro z hz s hs
    exact (norm_nonneg _).trans (hM (e.symm z) (by simpa [U'] using hz) s hs (free z s)
      (hfreeΩ z hz s hs))
  have hL_nonneg : ∀ z ∈ U', ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ L (e.symm z) s := by
    intro z hz s hs
    have hp : e.symm z ∈ U := by simpa [U'] using hz
    have hy₀Ω : free z s ∈ Ω := hfreeΩ z hz s hs
    let y₁ : ℂ := free z s + (ρ / 2 : ℝ)
    have hy₁ball : y₁ ∈ Metric.closedBall (free z s) ρ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : y₁ - free z s = (ρ / 2 : ℝ) := by simp [y₁]
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have hy₁Ω : y₁ ∈ Ω := by
      apply hball (e.symm z) hp s hs
      rw [← free_eq z s]
      exact hy₁ball
    have hdist : 0 < ‖free z s - y₁‖ := by
      have hdiff : free z s - y₁ = -((ρ / 2 : ℝ) : ℂ) := by simp [y₁]
      rw [hdiff, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      positivity
    have hboundL := hL (e.symm z) hp s hs (free z s) hy₀Ω y₁ hy₁Ω
    by_contra hneg
    have hprod : L (e.symm z) s * ‖free z s - y₁‖ < 0 :=
      mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hdist
    linarith [norm_nonneg (G (e.symm z) s (free z s) - G (e.symm z) s y₁)]
  have hMintLe : ∀ z ∈ U', ∀ t ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (M (e.symm z)) volume 0 t ∧
        ∫ s in (0 : ℝ)..t, M (e.symm z) s ≤ ρ := by
    intro z hz t ht
    have hp : e.symm z ∈ U := by simpa [U'] using hz
    have hAll := (hMi (e.symm z) hp).1
    have hsmall : IntervalIntegrable (M (e.symm z)) volume 0 t := by
      apply hAll.mono_set
      rw [uIcc_of_le ht.1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc (by norm_num) ht.2
    have htail : IntervalIntegrable (M (e.symm z)) volume t 1 := by
      apply hAll.mono_set
      rw [uIcc_of_le ht.2, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc ht.1 le_rfl
    have htailNonneg : 0 ≤ ∫ s in t..1, M (e.symm z) s :=
      intervalIntegral.integral_nonneg ht.2 fun s hs =>
        hM_nonneg z hz s ⟨le_trans ht.1 hs.1, hs.2⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hsmall htail
    exact ⟨hsmall, by linarith [(hMi (e.symm z) hp).2]⟩
  have hLintLe : ∀ z ∈ U', ∀ t ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (L (e.symm z)) volume 0 t ∧
        ∫ s in (0 : ℝ)..t, L (e.symm z) s ≤ 1 / 2 := by
    intro z hz t ht
    have hp : e.symm z ∈ U := by simpa [U'] using hz
    have hAll := (hLi (e.symm z) hp).1
    have hsmall : IntervalIntegrable (L (e.symm z)) volume 0 t := by
      apply hAll.mono_set
      rw [uIcc_of_le ht.1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc (by norm_num) ht.2
    have htail : IntervalIntegrable (L (e.symm z)) volume t 1 := by
      apply hAll.mono_set
      rw [uIcc_of_le ht.2, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc ht.1 le_rfl
    have htailNonneg : 0 ≤ ∫ s in t..1, L (e.symm z) s :=
      intervalIntegral.integral_nonneg ht.2 fun s hs =>
        hL_nonneg z hz s ⟨le_trans ht.1 hs.1, hs.2⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hsmall htail
    exact ⟨hsmall, by linarith [(hLi (e.symm z) hp).2]⟩
  have hdecayA : ∀ t : ℝ, AnalyticOnNhd ℂ (fun z => Complex.exp (-(lam' z * t))) U' := by
    intro t
    have hmul : AnalyticOnNhd ℂ (fun z => lam' z * (t : ℂ)) U' :=
      hlam'A.mul (analyticOnNhd_const :
        AnalyticOnNhd ℂ (fun _ : Fin n → ℂ => (t : ℂ)) U')
    simpa using hmul.neg.cexp
  have hfreeA : ∀ t : ℝ, AnalyticOnNhd ℂ (fun z => free z t) U' := by
    intro t
    simpa [free] using (hdecayA t).mul hy'
  have hdecayC : ContinuousOn (fun x : (Fin n → ℂ) × ℝ => Complex.exp (-(lam' x.1 * x.2)))
      (U' ×ˢ Icc (0 : ℝ) 1) := by
    have hlamC : ContinuousOn (fun x : (Fin n → ℂ) × ℝ => lam' x.1)
        (U' ×ˢ Icc (0 : ℝ) 1) :=
      hlam'A.continuousOn.comp continuousOn_fst fun x hx => hx.1
    have htC : ContinuousOn (fun x : (Fin n → ℂ) × ℝ => (x.2 : ℂ))
        (U' ×ˢ Icc (0 : ℝ) 1) :=
      Complex.continuous_ofReal.comp_continuousOn continuousOn_snd
    exact Complex.continuous_exp.comp_continuousOn (hlamC.mul htC).neg
  have hfreeC : ContinuousOn (fun x : (Fin n → ℂ) × ℝ => free x.1 x.2)
      (U' ×ˢ Icc (0 : ℝ) 1) := by
    have hyC : ContinuousOn (fun x : (Fin n → ℂ) × ℝ => y' x.1)
        (U' ×ˢ Icc (0 : ℝ) 1) :=
      hy'.continuousOn.comp continuousOn_fst fun x hx => hx.1
    exact (hdecayC.mul hyC).congr fun x _ => by simp [free, Pi.mul_apply]
  let iter : ℕ → (Fin n → ℂ) → ℝ → ℂ := fun k =>
    Nat.rec (motive := fun _ => (Fin n → ℂ) → ℝ → ℂ)
      (fun z t => free z t)
      (fun _ prev z t => free z t + Complex.exp (-(lam' z * t)) *
        ∫ s in (0 : ℝ)..t, Complex.exp (lam' z * s) * G' z s (prev z s)) k
  have iter_zero (z : Fin n → ℂ) (t : ℝ) : iter 0 z t = free z t := by
    rfl
  have iter_succ (k : ℕ) (z : Fin n → ℂ) (t : ℝ) :
      iter (k + 1) z t = free z t + Complex.exp (-(lam' z * t)) *
        ∫ s in (0 : ℝ)..t, Complex.exp (lam' z * s) * G' z s (iter k z s) := by
    rfl
  let Fk : ℕ → ℝ → (Fin n → ℂ) → ℂ := fun k s z =>
    Complex.exp (lam' z * s) * G' z s (iter k z s)
  have hstateΩ {k : ℕ}
      (hbnd : ∀ z ∈ U', ∀ t ∈ Icc (0 : ℝ) 1, ‖iter k z t - free z t‖ ≤ ρ)
      {z : Fin n → ℂ} (hz : z ∈ U') {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      iter k z s ∈ Ω := by
    have hp : e.symm z ∈ U := by simpa [U'] using hz
    apply hball (e.symm z) hp s hs
    rw [← free_eq z s, Metric.mem_closedBall, dist_eq_norm]
    exact hbnd z hz s hs
  have paramOfSafe : ∀ k,
      (∀ z ∈ U', ∀ t ∈ Icc (0 : ℝ) 1, ‖iter k z t - free z t‖ ≤ ρ) →
      (∀ t ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun z => iter k z t) U') →
      ContinuousOn (fun x : (Fin n → ℂ) × ℝ => iter k x.1 x.2) (U' ×ˢ Icc (0 : ℝ) 1) →
      ParamAnalytic U' (Fk k) 0 1 := by
    intro k hbnd hana hcont
    refine ⟨?_, ?_⟩
    · intro s hs
      have hGA : AnalyticOnNhd ℂ (fun z => G' z s (iter k z s)) U' := by
        have hstate : ∀ z ∈ U', iter k z s ∈ Ω := fun z hz => hstateΩ hbnd hz hs
        exact (hG'a s hs).comp₂ analyticOnNhd_id (hana s hs) fun z hz => ⟨hz, hstate z hz⟩
      have hEA : AnalyticOnNhd ℂ (fun z => Complex.exp (lam' z * s)) U' := by
        have hmul : AnalyticOnNhd ℂ (fun z => lam' z * (s : ℂ)) U' :=
          hlam'A.mul (analyticOnNhd_const :
            AnalyticOnNhd ℂ (fun _ : Fin n → ℂ => (s : ℂ)) U')
        simpa using hmul.cexp
      simpa [Fk] using hEA.mul hGA
    · have hswap : Continuous fun x : ℝ × (Fin n → ℂ) => (x.2, x.1) :=
        continuous_snd.prodMk continuous_fst
      have hswapMaps : MapsTo (fun x : ℝ × (Fin n → ℂ) => (x.2, x.1))
          (Icc (0 : ℝ) 1 ×ˢ U') (U' ×ˢ Icc (0 : ℝ) 1) := by
        rintro ⟨s, z⟩ ⟨hs, hz⟩
        exact ⟨hz, hs⟩
      have hstateC : ContinuousOn (fun x : ℝ × (Fin n → ℂ) => iter k x.2 x.1)
          (Icc (0 : ℝ) 1 ×ˢ U') :=
        hcont.comp hswap.continuousOn hswapMaps
      have hmapC : ContinuousOn
          (fun x : ℝ × (Fin n → ℂ) => (x.2, (x.1, iter k x.2 x.1)))
          (Icc (0 : ℝ) 1 ×ˢ U') :=
        continuousOn_snd.prodMk (continuousOn_fst.prodMk hstateC)
      have hmap : MapsTo (fun x : ℝ × (Fin n → ℂ) => (x.2, (x.1, iter k x.2 x.1)))
          (Icc (0 : ℝ) 1 ×ˢ U') (U' ×ˢ (Icc 0 1 ×ˢ Ω)) := by
        rintro ⟨s, z⟩ ⟨hs, hz⟩
        exact ⟨hz, hs, hstateΩ hbnd hz hs⟩
      have hGC : ContinuousOn (fun x : ℝ × (Fin n → ℂ) => G' x.2 x.1 (iter k x.2 x.1))
          (Icc (0 : ℝ) 1 ×ˢ U') := by
        simpa [G', Function.comp_def] using hG'c.comp hmapC hmap
      have hExpC : ContinuousOn (fun p : ℝ × (Fin n → ℂ) => Complex.exp (lam' p.2 * p.1))
          (Icc (0 : ℝ) 1 ×ˢ U') := by
        have hlamC : ContinuousOn (fun p : ℝ × (Fin n → ℂ) => lam' p.2)
            (Icc (0 : ℝ) 1 ×ˢ U') :=
          hlam'A.continuousOn.comp continuousOn_snd fun p hp => hp.2
        have hsC : ContinuousOn (fun p : ℝ × (Fin n → ℂ) => (p.1 : ℂ))
            (Icc (0 : ℝ) 1 ×ˢ U') :=
          Complex.continuous_ofReal.comp_continuousOn continuousOn_fst
        exact Complex.continuous_exp.comp_continuousOn (hlamC.mul hsC)
      exact (hExpC.mul hGC).congr fun p _ => by simp [Fk, Pi.mul_apply]
  have iterSafe : ∀ k,
      (∀ z ∈ U', ∀ t ∈ Icc (0 : ℝ) 1, ‖iter k z t - free z t‖ ≤ ρ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun z => iter k z t) U') ∧
      ContinuousOn (fun x : (Fin n → ℂ) × ℝ => iter k x.1 x.2)
        (U' ×ˢ Icc (0 : ℝ) 1) := by
    intro k
    induction k with
    | zero =>
        refine ⟨?_, ?_, ?_⟩
        · intro z hz t ht
          rw [iter_zero, sub_self, norm_zero]
          exact hρ.le
        · intro t _
          simpa [iter_zero] using hfreeA t
        · simpa [iter_zero] using hfreeC
    | succ k ih =>
        have hF : ParamAnalytic U' (Fk k) 0 1 := paramOfSafe k ih.1 ih.2.1 ih.2.2
        refine ⟨?_, ?_, ?_⟩
        · intro z hz t ht
          have hp : e.symm z ∈ U := by simpa [U'] using hz
          have hrepr : iter (k + 1) z t - free z t =
              ∫ s in (0 : ℝ)..t,
                Complex.exp (-(lam' z * (t - s))) * G' z s (iter k z s) := by
            rw [iter_succ k z t, add_sub_cancel_left]
            exact integral_mul_propagator (lam' z) t fun s => G' z s (iter k z s)
          rw [hrepr]
          have hbound : ∀ᵐ s ∂volume, s ∈ Ioc 0 t →
              ‖Complex.exp (-(lam' z * (t - s))) * G' z s (iter k z s)‖ ≤
                M (e.symm z) s := by
            apply MeasureTheory.ae_of_all
            intro s hs
            have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hs.1, hs.2.trans ht.2⟩
            have hyΩ : iter k z s ∈ Ω := hstateΩ ih.1 hz hs'
            exact le_trans
              (norm_mul_propagator_le (hlam're z hz) hs.2 (G' z s (iter k z s)))
              (hM (e.symm z) hp s hs' (iter k z s) hyΩ)
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le ht.1 hbound
            (hMintLe z hz t ht).1
          exact hnorm.trans (hMintLe z hz t ht).2
        · intro t ht
          have hInt := (hF.mono le_rfl ht.2).analyticOnNhd_integral hU'_open ht.1
          have hformula := (hfreeA t).add ((hdecayA t).mul hInt)
          exact hformula.congr hU'_open fun z _ => by
            rw [Pi.add_apply, iter_succ k z t]
        · have hfullA := hF.analyticOnNhd_integral hU'_open (by norm_num : (0 : ℝ) ≤ 1)
          have hprim := hF.continuousOn_primitive (by norm_num : (0 : ℝ) ≤ 1)
          have hswap : Continuous fun x : (Fin n → ℂ) × ℝ => (x.2, x.1) :=
            continuous_snd.prodMk continuous_fst
          have hswapMaps : MapsTo (fun x : (Fin n → ℂ) × ℝ => (x.2, x.1))
              (U' ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ U') := by
            rintro ⟨z, t⟩ ⟨hz, ht⟩
            exact ⟨ht, hz⟩
          have hprim' := hprim.comp hswap.continuousOn hswapMaps
          have hfullC : ContinuousOn
              (fun x : (Fin n → ℂ) × ℝ => ∫ s in (0 : ℝ)..1, Fk k s x.1)
              (U' ×ˢ Icc (0 : ℝ) 1) :=
            hfullA.continuousOn.comp continuousOn_fst fun x hx => hx.1
          have hIC : ContinuousOn (fun x : (Fin n → ℂ) × ℝ =>
              (∫ s in (0 : ℝ)..1, Fk k s x.1) - ∫ s in x.2..1, Fk k s x.1)
              (U' ×ˢ Icc (0 : ℝ) 1) := hfullC.sub hprim'
          have hsum := hfreeC.add (hdecayC.mul hIC)
          have hsum' : ContinuousOn
              (fun x : (Fin n → ℂ) × ℝ => free x.1 x.2 +
                Complex.exp (-(lam' x.1 * x.2)) *
                  ((∫ s in (0 : ℝ)..1, Fk k s x.1) - ∫ s in x.2..1, Fk k s x.1))
              (U' ×ˢ Icc (0 : ℝ) 1) :=
            hsum.congr fun x _ => by simp [free, Pi.add_apply, Pi.mul_apply]
          have heq : EqOn (fun x : (Fin n → ℂ) × ℝ => iter (k + 1) x.1 x.2)
              (fun x => free x.1 x.2 + Complex.exp (-(lam' x.1 * x.2)) *
                ((∫ s in (0 : ℝ)..1, Fk k s x.1) - ∫ s in x.2..1, Fk k s x.1))
              (U' ×ˢ Icc (0 : ℝ) 1) := by
            rintro ⟨z, t⟩ ⟨hz, ht⟩
            have hslice := hF.continuousOn_slice hz
            have h0t : ContinuousOn (fun s => Fk k s z) (Icc (0 : ℝ) t) :=
              hslice.mono (Icc_subset_Icc (by norm_num) ht.2)
            have ht1 : ContinuousOn (fun s => Fk k s z) (Icc t 1) :=
              hslice.mono (Icc_subset_Icc ht.1 le_rfl)
            have hInt0t : IntervalIntegrable (fun s => Fk k s z) volume 0 t :=
              h0t.intervalIntegrable_of_Icc ht.1
            have hIntt1 : IntervalIntegrable (fun s => Fk k s z) volume t 1 :=
              ht1.intervalIntegrable_of_Icc ht.2
            have hsplit := intervalIntegral.integral_add_adjacent_intervals hInt0t hIntt1
            have hIntEq : (∫ s in (0 : ℝ)..t, Fk k s z) =
                (∫ s in (0 : ℝ)..1, Fk k s z) - (∫ s in t..1, Fk k s z) := by
              calc
                _ = (∫ s in (0 : ℝ)..t, Fk k s z) + (∫ s in t..1, Fk k s z) -
                    (∫ s in t..1, Fk k s z) := by abel
                _ = _ := by rw [hsplit]
            change iter (k + 1) z t =
              free z t + Complex.exp (-(lam' z * t)) *
                ((∫ s in (0 : ℝ)..1, Fk k s z) - ∫ s in t..1, Fk k s z)
            rw [iter_succ k z t]
            simp only [Fk] at hIntEq
            rw [hIntEq]
          exact hsum'.congr heq
  have paramIter : ∀ k, ParamAnalytic U' (Fk k) 0 1 := fun k =>
    paramOfSafe k (iterSafe k).1 (iterSafe k).2.1 (iterSafe k).2.2
  have iterDiff : ∀ k, ∀ z ∈ U', ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iter (k + 1) z t - iter k z t‖ ≤ ρ / 2 ^ k := by
    intro k
    induction k with
    | zero =>
        intro z hz t ht
        rw [iter_zero]
        simpa [pow_zero, div_one] using (iterSafe 1).1 z hz t ht
    | succ k ih =>
        intro z hz t ht
        have hp : e.symm z ∈ U := by simpa [U'] using hz
        let c : ℝ := ρ / 2 ^ k
        have hc : 0 ≤ c := by positivity
        have hFnext : IntervalIntegrable (fun s => Fk (k + 1) s z) volume 0 t := by
          have hcont := (paramIter (k + 1)).continuousOn_slice hz
          exact (hcont.mono (Icc_subset_Icc (by norm_num) ht.2)).intervalIntegrable_of_Icc ht.1
        have hFprev : IntervalIntegrable (fun s => Fk k s z) volume 0 t := by
          have hcont := (paramIter k).continuousOn_slice hz
          exact (hcont.mono (Icc_subset_Icc (by norm_num) ht.2)).intervalIntegrable_of_Icc ht.1
        have hstep : iter (k + 2) z t - iter (k + 1) z t =
            ∫ s in (0 : ℝ)..t, Complex.exp (-(lam' z * (t - s))) *
              (G' z s (iter (k + 1) z s) - G' z s (iter k z s)) := by
          rw [iter_succ (k + 1) z t, iter_succ k z t]
          exact Eq.trans (by ring)
            (sub_integral_propagator (f := fun s => G' z s (iter (k + 1) z s))
              (g := fun s => G' z s (iter k z s)) hFnext hFprev)
        have hweight : IntervalIntegrable (fun s => L (e.symm z) s * c) volume 0 t :=
          (hLintLe z hz t ht).1.mul_const c
        have hbound : ∀ᵐ s ∂volume, s ∈ Ioc 0 t →
            ‖Complex.exp (-(lam' z * (t - s))) *
              (G' z s (iter (k + 1) z s) - G' z s (iter k z s))‖ ≤
              L (e.symm z) s * c := by
          apply MeasureTheory.ae_of_all
          intro s hs
          have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hs.1, hs.2.trans ht.2⟩
          have hpnext : iter (k + 1) z s ∈ Ω :=
            hstateΩ (k := k + 1) ((iterSafe (k + 1)).1) hz hs'
          have hpprev : iter k z s ∈ Ω :=
            hstateΩ (k := k) ((iterSafe k).1) hz hs'
          have hLip := hL (e.symm z) hp s hs' (iter (k + 1) z s) hpnext
            (iter k z s) hpprev
          calc
            ‖Complex.exp (-(lam' z * (t - s))) *
                (G' z s (iter (k + 1) z s) - G' z s (iter k z s))‖ ≤
                ‖G' z s (iter (k + 1) z s) - G' z s (iter k z s)‖ :=
              norm_mul_propagator_le (hlam're z hz) hs.2 _
            _ ≤ L (e.symm z) s * ‖iter (k + 1) z s - iter k z s‖ := hLip
            _ ≤ L (e.symm z) s * c :=
              mul_le_mul_of_nonneg_left (ih z hz s hs') (hL_nonneg z hz s hs')
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le ht.1 hbound hweight
        have hweightEq : (∫ s in (0 : ℝ)..t, L (e.symm z) s * c) =
            (∫ s in (0 : ℝ)..t, L (e.symm z) s) * c := by
          rw [intervalIntegral.integral_mul_const]
        have hboundInt : (∫ s in (0 : ℝ)..t, L (e.symm z) s * c) ≤ (1 / 2) * c := by
          rw [hweightEq]
          exact mul_le_mul_of_nonneg_right (hLintLe z hz t ht).2 hc
        rw [hstep]
        calc
          ‖∫ s in (0 : ℝ)..t, Complex.exp (-(lam' z * (t - s))) *
              (G' z s (iter (k + 1) z s) - G' z s (iter k z s))‖ ≤
              ∫ s in (0 : ℝ)..t, L (e.symm z) s * c := hnorm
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
    simpa [iterInc, major, div_eq_mul_inv, one_div, inv_pow] using iterDiff k x.1 hz x.2 ht
  have hseries := tendstoUniformlyOn_tsum_nat hmajor hincBound
  let uCoord : (Fin n → ℂ) × ℝ → ℂ := fun x => free x.1 x.2 + ∑' k, iterInc k x
  have htelescope : ∀ N z t,
      (∑ k ∈ Finset.range N, iterInc k (z, t)) = iter N z t - free z t := by
    intro N
    induction N with
    | zero =>
        intro z t
        rw [iter_zero, sub_self]
        simp [iterInc]
    | succ N ih =>
        intro z t
        rw [Finset.sum_range_succ, ih z t]
        simp only [iterInc]
        abel
  have hUniform : TendstoUniformlyOn (fun N x => iter N x.1 x.2) uCoord atTop D := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hseries ε hε] with N hN x hx
    have htel : iter N x.1 x.2 =
        free x.1 x.2 + ∑ k ∈ Finset.range N, iterInc k (x.1, x.2) := by
      calc
        iter N x.1 x.2 = (iter N x.1 x.2 - free x.1 x.2) + free x.1 x.2 := by abel
        _ = (∑ k ∈ Finset.range N, iterInc k (x.1, x.2)) + free x.1 x.2 := by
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
    exact Hilbert16.OneRateLayers.analyticOnNhd_of_tendstoUniformlyOn hU'_open
      (fun k => (iterSafe k).2.1 t ht) hslice
  have hCoordBound : ∀ z ∈ U', ∀ t ∈ Icc (0 : ℝ) 1, ‖uCoord (z, t) - free z t‖ ≤ ρ := by
    intro z hz t ht
    have htend : Tendsto (fun k => iter k z t) atTop (nhds (uCoord (z, t))) := by
      simpa using hUniform.tendsto_at (x := (z, t)) (show (z, t) ∈ D from ⟨hz, ht⟩)
    have hmem : ∀ k, iter k z t ∈ Metric.closedBall (free z t) ρ := by
      intro k
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (iterSafe k).1 z hz t ht
    have hlim : uCoord (z, t) ∈ Metric.closedBall (free z t) ρ :=
      Metric.isClosed_closedBall.mem_of_tendsto htend (Filter.Eventually.of_forall hmem)
    simpa [Metric.mem_closedBall, dist_eq_norm] using hlim
  let u : P → ℝ → ℂ := fun p t => uCoord (e p, t)
  have huAnalytic : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun p => u p t) U := by
    intro t ht
    have h := (hCoordAnalytic t ht).compContinuousLinearMap (u := e.toContinuousLinearMap)
    simpa [u, U', Function.comp_def] using h
  have huContinuous : ContinuousOn (fun x : P × ℝ => u x.1 x.2) (U ×ˢ Icc (0 : ℝ) 1) := by
    have hmap : Continuous fun x : P × ℝ => (e x.1, x.2) :=
      (e.continuous.comp continuous_fst).prodMk continuous_snd
    have hmaps : MapsTo (fun x : P × ℝ => (e x.1, x.2)) (U ×ˢ Icc (0 : ℝ) 1) D := by
      rintro ⟨p, t⟩ ⟨hp, ht⟩
      exact ⟨by simpa [D, U'] using hp, ht⟩
    have hc := hCoordCont.comp hmap.continuousOn hmaps
    simpa [u, Function.comp_def] using hc
  have huBound : ∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u p t - Complex.exp (-(lam p * t)) * y₀ p‖ ≤ ρ := by
    intro p hp t ht
    have hp' : e p ∈ U' := by simpa [U']
    simpa [u, free, lam', y'] using hCoordBound (e p) hp' t ht
  have hCoordIntegralEq : ∀ z ∈ U', ∀ t ∈ Icc (0 : ℝ) 1,
      uCoord (z, t) = free z t +
        ∫ s in (0 : ℝ)..t,
          Complex.exp (-(lam' z * (t - s))) * G' z s (uCoord (z, s)) := by
    intro z hz t ht
    have hp : e.symm z ∈ U := by simpa [U'] using hz
    have hlimitState : ∀ s ∈ Icc (0 : ℝ) 1, uCoord (z, s) ∈ Ω := by
      intro s hs
      apply hball (e.symm z) hp s hs
      rw [← free_eq z s, Metric.mem_closedBall, dist_eq_norm]
      exact hCoordBound z hz s hs
    have hsliceU : ContinuousOn (fun s => uCoord (z, s)) (Icc (0 : ℝ) 1) := by
      have hmap : ContinuousOn (fun s : ℝ => (z, s)) (Icc (0 : ℝ) 1) :=
        continuousOn_const.prodMk continuousOn_id
      have hmaps : MapsTo (fun s : ℝ => (z, s)) (Icc (0 : ℝ) 1) D := fun s hs => ⟨hz, hs⟩
      exact hCoordCont.comp hmap hmaps
    have hKerC : ContinuousOn (fun s : ℝ => Complex.exp (-(lam' z * (t - s))))
        (Icc (0 : ℝ) 1) := by
      fun_prop
    have hpathInt (φ : ℝ → ℂ) (hφ : ContinuousOn φ (Icc (0 : ℝ) 1))
        (hφΩ : ∀ s ∈ Icc (0 : ℝ) 1, φ s ∈ Ω) :
        IntervalIntegrable (fun s => Complex.exp (-(lam' z * (t - s))) * G' z s (φ s))
          volume 0 t := by
      have hGC : ContinuousOn (fun s => G' z s (φ s)) (Icc (0 : ℝ) 1) := by
        have hmap : ContinuousOn (fun s : ℝ => (z, (s, φ s))) (Icc 0 1) :=
          continuousOn_const.prodMk (continuousOn_id.prodMk hφ)
        have hmaps : MapsTo (fun s : ℝ => (z, (s, φ s))) (Icc 0 1)
            (U' ×ˢ (Icc 0 1 ×ˢ Ω)) := by
          intro s hs
          exact ⟨hz, hs, hφΩ s hs⟩
        simpa [G', Function.comp_def] using hG'c.comp hmap hmaps
      exact ((hKerC.mul hGC).mono (Icc_subset_Icc (by norm_num) ht.2)).intervalIntegrable_of_Icc
        ht.1
    have hsliceN (N : ℕ) : ContinuousOn (fun s => iter N z s) (Icc (0 : ℝ) 1) := by
      have hmap : ContinuousOn (fun s : ℝ => (z, s)) (Icc (0 : ℝ) 1) :=
        continuousOn_const.prodMk continuousOn_id
      have hmaps : MapsTo (fun s : ℝ => (z, s)) (Icc (0 : ℝ) 1) D := fun s hs => ⟨hz, hs⟩
      simpa [Function.comp_def] using (iterSafe N).2.2.comp hmap hmaps
    have hΩN (N : ℕ) : ∀ s ∈ Icc (0 : ℝ) 1, iter N z s ∈ Ω :=
      fun s hs => hstateΩ (k := N) ((iterSafe N).1) hz hs
    let gLimit : ℝ → ℂ := fun s =>
      Complex.exp (-(lam' z * (t - s))) * G' z s (uCoord (z, s))
    have hGlimInt : IntervalIntegrable gLimit volume 0 t :=
      hpathInt (fun s => uCoord (z, s)) hsliceU hlimitState
    have hgnInt (N : ℕ) : IntervalIntegrable
        (fun s => Complex.exp (-(lam' z * (t - s))) * G' z s (iter N z s)) volume 0 t :=
      hpathInt (fun s => iter N z s) (hsliceN N) (hΩN N)
    have hErrTendsto : Tendsto (fun N => ∫ s in (0 : ℝ)..t,
        (Complex.exp (-(lam' z * (t - s))) * G' z s (iter N z s) - gLimit s))
        atTop (nhds 0) := by
      apply (tendsto_iff_norm_sub_tendsto_zero).2
      apply Metric.tendsto_nhds.2
      intro ε hε
      have huniform := (Metric.tendstoUniformlyOn_iff.mp hUniform) ε hε
      filter_upwards [huniform] with N hN
      have hweight : IntervalIntegrable (fun s => L (e.symm z) s * ε) volume 0 t :=
        (hLintLe z hz t ht).1.mul_const ε
      have hbound : ∀ᵐ s ∂volume, s ∈ Ioc 0 t →
          ‖Complex.exp (-(lam' z * (t - s))) * G' z s (iter N z s) - gLimit s‖ ≤
            L (e.symm z) s * ε := by
        apply MeasureTheory.ae_of_all
        intro s hs
        have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hs.1, hs.2.trans ht.2⟩
        have hdist : ‖iter N z s - uCoord (z, s)‖ < ε := by
          have h := hN (z, s) ⟨hz, hs'⟩
          simpa [dist_eq_norm, norm_sub_rev] using h
        have hLip := hL (e.symm z) hp s hs' (iter N z s) (hΩN N s hs')
          (uCoord (z, s)) (hlimitState s hs')
        simp only [gLimit]
        rw [← mul_sub]
        exact le_trans (norm_mul_propagator_le (hlam're z hz) hs.2 _)
          (le_trans hLip (mul_le_mul_of_nonneg_left hdist.le (hL_nonneg z hz s hs')))
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le ht.1 hbound hweight
      have hweightEq : (∫ s in (0 : ℝ)..t, L (e.symm z) s * ε) =
          (∫ s in (0 : ℝ)..t, L (e.symm z) s) * ε := by
        rw [intervalIntegral.integral_mul_const]
      have hnormBound : ‖(∫ s in (0 : ℝ)..t,
          (Complex.exp (-(lam' z * (t - s))) * G' z s (iter N z s) - gLimit s)) - 0‖ ≤
          ε / 2 := by
        rw [sub_zero]
        calc
          _ ≤ ∫ s in (0 : ℝ)..t, L (e.symm z) s * ε := hnorm
          _ = (∫ s in (0 : ℝ)..t, L (e.symm z) s) * ε := hweightEq
          _ ≤ (1 / 2) * ε := mul_le_mul_of_nonneg_right (hLintLe z hz t ht).2 hε.le
          _ = ε / 2 := by ring
      simpa [dist_eq_norm] using lt_of_le_of_lt hnormBound (by linarith : ε / 2 < ε)
    have hErrAdd : Tendsto (fun N =>
        (∫ s in (0 : ℝ)..t,
          (Complex.exp (-(lam' z * (t - s))) * G' z s (iter N z s) - gLimit s)) +
          ∫ s in (0 : ℝ)..t, gLimit s)
        atTop (nhds (∫ s in (0 : ℝ)..t, gLimit s)) := by
      simpa [zero_add] using hErrTendsto.add_const (∫ s in (0 : ℝ)..t, gLimit s)
    have hIntegralTendsto : Tendsto (fun N => ∫ s in (0 : ℝ)..t,
        Complex.exp (-(lam' z * (t - s))) * G' z s (iter N z s))
        atTop (nhds (∫ s in (0 : ℝ)..t, gLimit s)) := by
      have hfun : (fun N => ∫ s in (0 : ℝ)..t,
            Complex.exp (-(lam' z * (t - s))) * G' z s (iter N z s)) =
          fun N => (∫ s in (0 : ℝ)..t,
            (Complex.exp (-(lam' z * (t - s))) * G' z s (iter N z s) - gLimit s)) +
            ∫ s in (0 : ℝ)..t, gLimit s := by
        funext N
        have hsub := intervalIntegral.integral_sub (hgnInt N) hGlimInt
        rw [hsub]
        abel
      rw [hfun]
      exact hErrAdd
    have hiterTendsto : Tendsto (fun N => iter N z t) atTop (nhds (uCoord (z, t))) := by
      simpa using hUniform.tendsto_at (x := (z, t)) (show (z, t) ∈ D from ⟨hz, ht⟩)
    have hiterNext := hiterTendsto.comp (tendsto_add_atTop_nat 1)
    have hrec (N : ℕ) : iter (N + 1) z t = free z t +
        ∫ s in (0 : ℝ)..t,
          Complex.exp (-(lam' z * (t - s))) * G' z s (iter N z s) := by
      rw [iter_succ N z t]
      exact congrArg (fun w => free z t + w)
        (integral_mul_propagator (lam' z) t (fun s => G' z s (iter N z s)))
    have hiterNext' : Tendsto (fun N => iter (N + 1) z t) atTop (nhds (uCoord (z, t))) := by
      simpa only [Function.comp_def] using hiterNext
    have hrecFun : (fun N => iter (N + 1) z t) =
        fun N => free z t + ∫ s in (0 : ℝ)..t,
          Complex.exp (-(lam' z * (t - s))) * G' z s (iter N z s) := by
      funext N
      exact hrec N
    rw [hrecFun] at hiterNext'
    exact tendsto_nhds_unique hiterNext' (hIntegralTendsto.const_add (free z t))
  have iterReal : ∀ k, ∀ z ∈ U', (lam' z).im = 0 → (y' z).im = 0 →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ω, y.im = 0 → (G' z s y).im = 0) →
      ∀ t ∈ Icc (0 : ℝ) 1, (iter k z t).im = 0 := by
    intro k
    induction k with
    | zero =>
        intro z hz hlamIm hyIm _hG t ht
        rw [iter_zero]
        exact im_mul_eq_zero_of_im_eq_zero (im_exp_neg_real_mul hlamIm t) hyIm
    | succ k ih =>
        intro z hz hlamIm hyIm hGreal t ht
        have hIntIm : (∫ s in (0 : ℝ)..t,
            Complex.exp (lam' z * s) * G' z s (iter k z s)).im = 0 := by
          have hEq : EqOn (fun s : ℝ => Complex.exp (lam' z * s) * G' z s (iter k z s))
              (fun s : ℝ => ((Complex.exp (lam' z * s) * G' z s (iter k z s)).re : ℂ))
              (uIcc (0 : ℝ) t) := by
            intro s hs
            have hs' : s ∈ Icc (0 : ℝ) 1 := by
              rw [uIcc_of_le ht.1] at hs
              exact ⟨hs.1, hs.2.trans ht.2⟩
            have hGIm := hGreal s hs' (iter k z s)
              (hstateΩ (k := k) ((iterSafe k).1) hz hs')
              (ih z hz hlamIm hyIm hGreal s hs')
            have hprodIm := im_mul_eq_zero_of_im_eq_zero (im_exp_real_mul hlamIm s) hGIm
            apply Complex.ext
            · rfl
            · simpa [Complex.ofReal_im] using hprodIm
          rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_ofReal]
          simp
        rw [iter_succ k z t]
        exact im_add_eq_zero_of_im_eq_zero
          (im_mul_eq_zero_of_im_eq_zero (im_exp_neg_real_mul hlamIm t) hyIm)
          (im_mul_eq_zero_of_im_eq_zero (im_exp_neg_real_mul hlamIm t) hIntIm)
  have huReal : ∀ p ∈ U, (lam p).im = 0 → (y₀ p).im = 0 →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ω, y.im = 0 → (G p s y).im = 0) →
      ∀ t ∈ Icc (0 : ℝ) 1, (u p t).im = 0 := by
    intro p hp hlamIm hy₀Real hGreal t ht
    have hz : e p ∈ U' := by simpa [U']
    have hlamReal : (lam' (e p)).im = 0 := by simpa [lam'] using hlamIm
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
      simp [iterReal k (e p) hz hlamReal hyReal hGreal' t ht]
    have himLim := isClosed_singleton.mem_of_tendsto himTendsto
      (Filter.Eventually.of_forall himMem)
    simpa [u] using himLim
  refine ⟨u, huAnalytic, huContinuous, ?_, huReal⟩
  intro p hp t ht
  have hp' : e p ∈ U' := by simpa [U']
  refine ⟨huBound p hp t ht, ?_⟩
  simpa [u, free, lam', y', G'] using hCoordIntegralEq (e p) hp' t ht

end Hilbert16.MixedLayers
