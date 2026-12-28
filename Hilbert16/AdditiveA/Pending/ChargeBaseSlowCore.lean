import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Assembly
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Exists
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Factors
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The core of the slow primitive decomposition of the charge coefficients of the damped passage
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The core of the slow primitive decomposition of the charge coefficients of the damped passage
(the first ten fields of `AdditiveASlowChargeParts`), read under the ratio cap `128`: prefactors,
analytic Gevrey fringe coefficients stable under neighbouring finite anchors, the truncated charge
sum approximated by the fringe sum, the canonical formal coefficients with their bound, the optimal
inner expansion, and the infinite-anchor profile jets with power accuracy (`06-additive.tex:1299–1311`).
Source: `06-additive.tex:729–960,970–976,1079–1089,1162–1208,1279–1365`. -/
theorem exists_additiveA_slow_core_of_charge_coeffs {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    ∃ (prefactors : Bool → ℕ → Finset (ℤ × ℤ × ℕ × ℕ))
      (fringe : Bool → ℕ → ℤ × ℤ × ℕ × ℕ → ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
      (formal : Bool → ℕ → ℤ × ℤ × ℕ × ℕ → ℕ → ℕ → (Fin 5 → ℕ) → ComplexSpace a → ℂ)
      (infinite : Bool → ℕ → ℤ × ℤ × ℕ × ℕ → ℕ → (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) →
        ComplexSpace a → ℂ),
      (∀ (upper : Bool) n π j (R : ℝ),
        AnalyticOnNhd ℂ
          (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => fringe upper n π j R p.1 p.2.1 p.2.2)
          {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧
            p.2.1 ∈ Metric.ball 0 (2 * r) ∧ p.2.2 ∈ room ∧
            ‖p.2.1 0‖ ^ d * R < 128 * ‖p.1‖}) ∧
      (∀ (upper : Bool) n π, ∃ G : ℝ, 0 < G ∧
        ∀ (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
          q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball 0 (2 * r) →
            w ∈ room → ‖ζ 0‖ ^ d * R < 128 * ‖q‖ →
              ‖fringe upper n π j R q ζ w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ)) ∧
      (∀ (upper : Bool) n π, ∃ G c A P : ℝ, 0 < G ∧ 0 < c ∧ 0 < A ∧ 0 < P ∧
        ∀ (j : ℕ) (R R' : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
          1 ≤ R → R ≤ R' → R' ≤ 2 * R →
          q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball 0 (2 * r) →
          w ∈ room → ‖ζ 0‖ ^ d * R' < 128 * ‖q‖ →
            ‖fringe upper n π j R q ζ w - fringe upper n π j R' q ζ w‖ ≤
              A * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P * Real.exp (-c * R)) ∧
      (∀ (upper : Bool) (K_budget : ℕ), ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
        ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
        ∃ T_trunc decay C_trunc : ℝ, 0 < decay ∧ 0 < C_trunc ∧
        ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T_trunc < ‖Q‖ →
          ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
          ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
            ‖(∑ n ∈ Finset.range (K_budget + 1),
                Complex.exp (-(n : ℂ) * (Q - q)) *
                  additiveAChargeCoefficient L upper n q Q (additiveAComplexBoundedCLM C w)) -
              chargeFringeSum d (prefactors upper) (fringe upper) K_budget J R q Q w‖ ≤
              C_trunc * ((1 + ‖Q‖) ^ C_trunc * ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1) +
                Real.exp (-(decay * ‖Q‖)))) ∧
      (∀ (upper : Bool) n π jQ jq κ', AnalyticOnNhd ℂ (formal upper n π jQ jq κ') room) ∧
      (∀ (upper : Bool) n π, ∃ G : ℝ, 0 < G ∧
        ∀ (jQ jq : ℕ) (κ' : Fin 5 → ℕ), ∀ w ∈ room,
          ‖formal upper n π jQ jq κ' w‖ ≤
            G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
              (2 * (2 * r)) ^ (∑ i, κ' i)) ∧
      (∀ (upper : Bool) n π, ∃ G proportion₀ : ℝ, 0 < G ∧ 0 < proportion₀ ∧
        ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
        ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
        ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
          q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball 0 (2 * r) →
          w ∈ room → ‖ζ 0‖ ^ d * R < 128 * ‖q‖ →
            ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
            ‖fringe upper n π jQ R q ζ w -
                ∑ jq ∈ Finset.range J,
                  chargeSeries (fun κ' => formal upper n π jQ jq κ' w) ζ * q⁻¹ ^ jq‖ ≤
              constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖))) ∧
      (∀ (upper : Bool) n π jQ α,
        AnalyticOnNhd ℂ
          (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => infinite upper n π jQ α p.1 p.2.1 p.2.2)
          (additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room)) ∧
      (∀ (upper : Bool) n π, ∃ G : ℝ, 0 < G ∧ ∀ N : ℕ, ∃ constant : ℝ,
        0 < constant ∧ ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
          q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball 0 (2 * r / 2) →
          w ∈ room → ‖ζ 0‖ ^ d * R < 128 * ‖q‖ →
            ‖fringe upper n π jQ R q ζ w -
                chargeProfileSum N (infinite upper n π jQ) q ζ w‖ ≤
              constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
                (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)) ∧
      (∀ (upper : Bool) n π (α : Fin 2 → ℕ), ∃ G proportion₀ : ℝ, 0 < G ∧
        0 < proportion₀ ∧ ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
        ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
        ∀ (jQ : ℕ) (q : ℂ) (ζ' : Fin 3 → ℂ) (w : ComplexSpace a),
          q ∈ additiveInnerRoom θ₀ α₀ upper → ζ' ∈ Metric.ball 0 (2 * r) → w ∈ room →
          ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
            ‖infinite upper n π jQ α q ζ' w -
                ∑ jq ∈ Finset.range J,
                  chargeSeries
                    (fun κ' => formal upper n π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
                    ζ' * q⁻¹ ^ jq‖ ≤
              constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖))) := by
  have hr : 0 < additiveAChargeRadius (additiveASlowDenominator S) := by
    unfold additiveAChargeRadius; positivity
  exact slow_core_of_factors hr
    (by linarith [le_max_left 1 L.geometry.threshold]) (by linarith)
    (fun upper n => (exists_slowChargeFactors P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper n).some)

end Hilbert16.AdditiveA
