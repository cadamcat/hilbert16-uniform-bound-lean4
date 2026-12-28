import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Factors
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Analyticity of the formal coefficients built from the factors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers (smallTaylorCoeff)
open scoped BigOperators

namespace SlowChargeFactors

variable {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
  {F : ℂ → ℂ → ComplexSpace a → ℂ}

/-- Taylor coefficients in the small arguments at the points with zero small arguments of a function
analytic on a set are analytic in the ordinary point, as long as the zero small point stays in that set. -/
private theorem smallTaylorCoeff_analyticOnNhd_slice {p : ℕ}
    (f : (Fin p → ℂ) × ComplexSpace a → ℂ)
    {U : Set ((Fin p → ℂ) × ComplexSpace a)} (hf : AnalyticOnNhd ℂ f U) (β : Fin p → ℕ) :
    AnalyticOnNhd ℂ (fun w : ComplexSpace a => smallTaylorCoeff f (0, w) β)
      {w | ((0 : Fin p → ℂ), w) ∈ U} := by
  intro w hw
  have hI : AnalyticAt ℂ (iteratedFDeriv ℂ (Hilbert16.OneRateLayers.multiIndexList β).length f)
      ((0 : Fin p → ℂ), w) :=
    hf.iteratedFDeriv (Hilbert16.OneRateLayers.multiIndexList β).length ((0 : Fin p → ℂ), w) hw
  have hφ : AnalyticAt ℂ (fun w' : ComplexSpace a => ((0 : Fin p → ℂ), w')) w :=
    analyticAt_const.prod analyticAt_id
  have hcomp : AnalyticAt ℂ (fun w' : ComplexSpace a =>
      iteratedFDeriv ℂ (Hilbert16.OneRateLayers.multiIndexList β).length f ((0 : Fin p → ℂ), w')) w :=
    hI.comp hφ
  set v : Fin (Hilbert16.OneRateLayers.multiIndexList β).length → (Fin p → ℂ) × ComplexSpace a :=
    fun i => ((Pi.single ((Hilbert16.OneRateLayers.multiIndexList β).get i) 1 : Fin p → ℂ),
      (0 : ComplexSpace a))
  have hev : AnalyticAt ℂ (fun g : ContinuousMultilinearMap ℂ
      (fun _ : Fin (Hilbert16.OneRateLayers.multiIndexList β).length => (Fin p → ℂ) × ComplexSpace a) ℂ
        => g v)
      (iteratedFDeriv ℂ (Hilbert16.OneRateLayers.multiIndexList β).length f ((0 : Fin p → ℂ), w)) :=
    (ContinuousMultilinearMap.apply ℂ _ ℂ v).analyticAt _
  have h2 : AnalyticAt ℂ (fun w' : ComplexSpace a =>
      iteratedFDeriv ℂ (Hilbert16.OneRateLayers.multiIndexList β).length f ((0 : Fin p → ℂ), w') v) w :=
    AnalyticAt.comp (f := fun w' : ComplexSpace a =>
      iteratedFDeriv ℂ (Hilbert16.OneRateLayers.multiIndexList β).length f ((0 : Fin p → ℂ), w')) hev hcomp
  have hne : (∏ t, ((β t).factorial : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro t _
    exact_mod_cast Nat.factorial_ne_zero _
  unfold smallTaylorCoeff
  exact h2.div analyticAt_const hne

/-- Each canonical formal coefficient is analytic in the bounded arguments.
Proof sketch: `formalProduct jQ jq` is analytic on `ball 0 formalRadius ×ˢ room` (finite sum of products of
`Φ.outerFormal_analytic` and `Φ.innerFormal_analytic` composed with `p ↦ (p.1 0, p.2)`). At `w ∈ room`,
`(0, w)` lies in that set (`0 < formalRadius` from `4 r < formalRadius`, `0 < r`), so the iterated derivative
`iteratedFDeriv ℂ m (formalProduct jQ jq)` is analytic at `(0, w)` (`AnalyticAt.iteratedFDeriv`); compose
with `w ↦ (0, w)` and apply to the fixed directions of `smallTaylorCoeff` (a continuous linear evaluation).
Source: `06-additive.tex:296–300,1279–1365`. -/
theorem formalCoeff_analytic (hr : 0 < r) (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F)
    (jQ jq : ℕ) (κ : Fin 5 → ℕ) : AnalyticOnNhd ℂ (Φ.formalCoeff jQ jq κ) room := by
  have hR : 0 < Φ.formalRadius := by linarith [Φ.formalRadius_gt]
  have hprod : AnalyticOnNhd ℂ (Φ.formalProduct jQ jq)
      (Metric.ball (0 : Fin 5 → ℂ) Φ.formalRadius ×ˢ room) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Set.mem_prod.mp hp
    have hnorm : ‖p.1‖ < Φ.formalRadius := by
      rwa [Metric.mem_ball, dist_zero_right] at hp1
    have hmem : (p.1 0, p.2) ∈ Metric.ball (0 : ℂ) Φ.formalRadius ×ˢ room := by
      refine Set.mk_mem_prod ?_ hp2
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (norm_le_pi_norm p.1 0) hnorm
    have hproj : AnalyticAt ℂ (fun x : Fin 5 → ℂ => x 0) p.1 :=
      (ContinuousLinearMap.proj 0 : (Fin 5 → ℂ) →L[ℂ] ℂ).analyticAt p.1
    have hL : AnalyticAt ℂ (fun q : (Fin 5 → ℂ) × ComplexSpace a => (q.1 0, q.2)) p :=
      AnalyticAt.prod (hproj.comp analyticAt_fst) analyticAt_snd
    unfold formalProduct
    refine Finset.analyticAt_fun_sum _ fun k _ => ?_
    have hA : AnalyticAt ℂ (fun q : (Fin 5 → ℂ) × ComplexSpace a => Φ.outerFormal jQ k q.1 q.2) p :=
      Φ.outerFormal_analytic jQ k p hp
    have hB : AnalyticAt ℂ
        (fun q : (Fin 5 → ℂ) × ComplexSpace a => Φ.innerFormal (jq - k) (q.1 0) q.2) p :=
      AnalyticAt.comp (g := fun z : ℂ × ComplexSpace a => Φ.innerFormal (jq - k) z.1 z.2)
        (f := fun q : (Fin 5 → ℂ) × ComplexSpace a => (q.1 0, q.2))
        (Φ.innerFormal_analytic (jq - k) (p.1 0, p.2) hmem) hL
    exact hA.mul hB
  have hslice := smallTaylorCoeff_analyticOnNhd_slice (Φ.formalProduct jQ jq) hprod κ
  intro w hw
  have hmem : w ∈ {w : ComplexSpace a | ((0 : Fin 5 → ℂ), w) ∈
      Metric.ball (0 : Fin 5 → ℂ) Φ.formalRadius ×ˢ room} :=
    Set.mk_mem_prod (Metric.mem_ball_self hR) hw
  exact hslice w hmem

end SlowChargeFactors

end Hilbert16.AdditiveA
