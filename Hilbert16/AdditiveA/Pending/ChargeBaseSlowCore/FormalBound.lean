import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Factors
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.SmallTaylorCauchy
/-! # Cauchy bound of the formal coefficients built from the factors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers (smallTaylorCoeff)
open scoped BigOperators

namespace SlowChargeFactors

variable {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
  {F : ℂ → ℂ → ComplexSpace a → ℂ}

/-- The coefficient sum `formalProduct jQ jq` is analytic at a point whose small part lies in the open
ball of radius `formalRadius` and whose bounded part lies in `room`. -/
private theorem formalProduct_analyticAt (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F)
    (jQ jq : ℕ) {y : (Fin 5 → ℂ) × ComplexSpace a} (hy1 : ‖y.1‖ < Φ.formalRadius)
    (hy2 : y.2 ∈ room) :
    AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => Φ.formalProduct jQ jq p) y := by
  have hz : ‖y.1 0‖ < Φ.formalRadius :=
    lt_of_le_of_lt (norm_le_pi_norm y.1 0) hy1
  have hball : y.1 ∈ Metric.ball (0 : Fin 5 → ℂ) Φ.formalRadius := by
    rw [mem_ball_zero_iff]; exact hy1
  have hballz : y.1 0 ∈ Metric.ball (0 : ℂ) Φ.formalRadius := by
    rw [mem_ball_zero_iff]; exact hz
  unfold formalProduct
  apply Finset.analyticAt_fun_sum
  intro k _
  have hA : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => Φ.outerFormal jQ k p.1 p.2) y :=
    Φ.outerFormal_analytic jQ k y ⟨hball, hy2⟩
  have hproj : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => p.1 0) y :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0).comp
      (ContinuousLinearMap.fst ℂ (Fin 5 → ℂ) (ComplexSpace a))).analyticAt y
  have hφ : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => (p.1 0, p.2)) y :=
    AnalyticAt.prod hproj analyticAt_snd
  have hB : AnalyticAt ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a => Φ.innerFormal (jq - k) (p.1 0) p.2) y :=
    AnalyticAt.comp (g := fun q : ℂ × ComplexSpace a => Φ.innerFormal (jq - k) q.1 q.2)
      (f := fun p : (Fin 5 → ℂ) × ComplexSpace a => (p.1 0, p.2)) (x := y)
      (Φ.innerFormal_analytic (jq - k) (y.1 0, y.2) ⟨hballz, hy2⟩) hφ
  exact hA.mul hB

/-- On the small part of norm below `formalRadius`, the coefficient sum is bounded by
`(jq + 1) g ^ (jQ + jq + 2) jQ! jq!`, using `k! (jq - k)! ≤ jq!`. -/
private theorem formalProduct_norm_le (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F)
    (jQ jq : ℕ) {y : (Fin 5 → ℂ) × ComplexSpace a} (hy1 : ‖y.1‖ < Φ.formalRadius)
    (hy2 : y.2 ∈ room) :
    ‖Φ.formalProduct jQ jq y‖ ≤
      ((jq : ℝ) + 1) * Φ.gevrey ^ (jQ + jq + 2) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) := by
  have hg0 : 0 ≤ Φ.gevrey := le_trans zero_le_one Φ.one_le_gevrey
  have hz : ‖y.1 0‖ < Φ.formalRadius :=
    lt_of_le_of_lt (norm_le_pi_norm y.1 0) hy1
  have hball : y.1 ∈ Metric.ball (0 : Fin 5 → ℂ) Φ.formalRadius := by
    rw [mem_ball_zero_iff]; exact hy1
  unfold formalProduct
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range (jq + 1),
      ‖Φ.outerFormal jQ k y.1 y.2 * Φ.innerFormal (jq - k) (y.1 0) y.2‖ ≤
        Φ.gevrey ^ (jQ + jq + 2) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) := by
    intro k hk
    have hkq : k ≤ jq := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [norm_mul]
    have h1 := Φ.outerFormal_bound jQ k y.1 y.2 hball hy2
    have h2 := Φ.innerFormal_bound (jq - k) (y.1 0) y.2 hz hy2
    have hnn : 0 ≤ Φ.gevrey ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ) :=
      mul_nonneg (mul_nonneg (pow_nonneg hg0 _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hprod := mul_le_mul h1 h2 (norm_nonneg _) hnn
    have hexp : Φ.gevrey ^ (jQ + k + 1) * Φ.gevrey ^ (jq - k + 1) = Φ.gevrey ^ (jQ + jq + 2) := by
      rw [← pow_add]; congr 1; omega
    have hfac : (k.factorial : ℝ) * ((jq - k).factorial : ℝ) ≤ (jq.factorial : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial hkq)
    have hreassoc : (Φ.gevrey ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ)) *
        (Φ.gevrey ^ (jq - k + 1) * ((jq - k).factorial : ℝ)) =
          Φ.gevrey ^ (jQ + jq + 2) * (jQ.factorial : ℝ) *
            ((k.factorial : ℝ) * ((jq - k).factorial : ℝ)) := by
      rw [← hexp]; ring
    refine hprod.trans ((le_of_eq hreassoc).trans ?_)
    exact mul_le_mul_of_nonneg_left hfac
      (mul_nonneg (pow_nonneg hg0 _) (Nat.cast_nonneg _))
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- The canonical formal coefficients satisfy the Gevrey–Cauchy bound with base `2 (2 r)`.
Proof sketch: on the closed polydisc of radius `4 r` about `0` (inside `ball 0 formalRadius`) with `w ∈ room`
fixed, `‖formalProduct jQ jq‖ ≤ ∑_{k ≤ jq} g^{jQ+k+1} jQ! k! g^{jq-k+1} (jq-k)! ≤ (jq + 1) g^{jQ+jq+2} jQ! jq!`
(`k! (jq-k)! ≤ jq!`); `OneRateLayers.smallTaylorCoeff_norm_le_polydisc` with `ρ = 4 r` gives
`‖formalCoeff‖ ≤ M / (4 r) ^ |κ|`. Take `G := 2 * g ^ 2` (`jq + 1 ≤ 2 ^ (jQ+jq+1)`, `1 ≤ g`).
Source: `06-additive.tex:296–300,1279–1365`. -/
theorem exists_formalCoeff_bound (hr : 0 < r) (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) :
    ∃ G : ℝ, 0 < G ∧
      ∀ (jQ jq : ℕ) (κ : Fin 5 → ℕ), ∀ w ∈ room,
        ‖Φ.formalCoeff jQ jq κ w‖ ≤
          G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * (2 * r)) ^ (∑ i, κ i) := by
  have hg1 : 1 ≤ Φ.gevrey := Φ.one_le_gevrey
  have hg0 : 0 < Φ.gevrey := lt_of_lt_of_le zero_lt_one hg1
  have hρ : 0 < 4 * r := by linarith
  refine ⟨2 * Φ.gevrey ^ 2, mul_pos two_pos (pow_pos hg0 2), ?_⟩
  intro jQ jq κ w hw
  have hf : ∀ y : (Fin 5 → ℂ) × ComplexSpace a, y.2 = w →
      (∀ t, ‖y.1 t - (0 : Fin 5 → ℂ) t‖ ≤ 4 * r) →
      AnalyticAt ℂ (Φ.formalProduct jQ jq) y ∧
        ‖Φ.formalProduct jQ jq y‖ ≤
          ((jq : ℝ) + 1) * Φ.gevrey ^ (jQ + jq + 2) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) := by
    intro y hy2 hy1
    have hn : ‖y.1‖ ≤ 4 * r :=
      (pi_norm_le_iff_of_nonneg hρ.le).2 (fun t => by simpa using hy1 t)
    have hlt : ‖y.1‖ < Φ.formalRadius := lt_of_le_of_lt hn Φ.formalRadius_gt
    have hroom : y.2 ∈ room := by rw [hy2]; exact hw
    exact ⟨formalProduct_analyticAt Φ jQ jq hlt hroom, formalProduct_norm_le Φ jQ jq hlt hroom⟩
  have hcoeff := Hilbert16.OneRateLayers.smallTaylorCoeff_norm_le_polydisc
    (f := Φ.formalProduct jQ jq) (c := ((0 : Fin 5 → ℂ), w)) (ρ := 4 * r)
    (M := ((jq : ℝ) + 1) * Φ.gevrey ^ (jQ + jq + 2) * (jQ.factorial : ℝ) * (jq.factorial : ℝ))
    hρ hf κ
  have hn : (jq : ℝ) + 1 ≤ 2 ^ (jQ + jq + 1) := by
    have hnat : jq + 1 ≤ 2 ^ (jQ + jq + 1) :=
      le_trans (by omega) (Nat.lt_two_pow_self).le
    exact_mod_cast hnat
  have h2 : Φ.gevrey ^ (jQ + jq + 2) ≤ (Φ.gevrey ^ 2) ^ (jQ + jq + 1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hg1 (by omega)
  have hA : ((jq : ℝ) + 1) * Φ.gevrey ^ (jQ + jq + 2) ≤
      2 ^ (jQ + jq + 1) * (Φ.gevrey ^ 2) ^ (jQ + jq + 1) :=
    mul_le_mul hn h2 (pow_nonneg hg0.le _) (by positivity)
  have hB : ((jq : ℝ) + 1) * Φ.gevrey ^ (jQ + jq + 2) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) ≤
      (2 * Φ.gevrey ^ 2) ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (by positivity)) (by positivity)
  show ‖smallTaylorCoeff (Φ.formalProduct jQ jq) (0, w) κ‖ ≤ _
  refine hcoeff.trans ?_
  rw [show (2 : ℝ) * (2 * r) = 4 * r by ring]
  exact div_le_div_of_nonneg_right hB (pow_nonneg hρ.le _)

end SlowChargeFactors

end Hilbert16.AdditiveA
