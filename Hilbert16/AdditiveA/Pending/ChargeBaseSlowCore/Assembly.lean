import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Factors
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalAnalytic
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalBound
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FringeAnalytic
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FringeAnchor
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FringeBound
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InfiniteAnalytic
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InfiniteAnchor
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InfiniteFormal
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerExpansion
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Truncation
import Hilbert16.Blueprint.Controls
/-!
# The slow core from the outer and inner factors of the charge coefficients

Given outer and inner factors of every charge coefficient on both lateral determinations, the single
prefactor `(0, 0, 0, 0)`, the fringe coefficients `outer j · inner`, the canonical formal coefficients
and the infinite-anchor profile coefficients built from them (`Defs.lean`) satisfy the ten fields of
the slow core. Source: `06-additive.tex:1005–1020,1173–1208,1279–1365`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The ten fields of the slow core from outer and inner factors of the charge coefficients `F`. -/
theorem slow_core_of_factors {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    (hr : 0 < r) (hθ₀ : 1 ≤ θ₀) (hs₀ : 0 ≤ s₀)
    {F : Bool → ℕ → ℂ → ℂ → ComplexSpace a → ℂ}
    (Φ : ∀ upper n, SlowChargeFactors d r θ₀ s₀ α₀ room upper (F upper n)) :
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
                Complex.exp (-(n : ℂ) * (Q - q)) * F upper n q Q w) -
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
              constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖))) :=
  ⟨fun _ _ => {((0 : ℤ), (0 : ℤ), (0 : ℕ), (0 : ℕ))},
    fun upper n _ j R q ζ w => (Φ upper n).fringeCoeff j R q ζ w,
    fun upper n _ jQ jq κ w => (Φ upper n).formalCoeff jQ jq κ w,
    fun upper n _ jQ α q ζ' w => (Φ upper n).infiniteCoeff jQ α q ζ' w,
    fun upper n _ j R => (Φ upper n).fringeCoeff_analytic j R,
    fun upper n _ => (Φ upper n).exists_fringeCoeff_bound,
    fun upper n _ => (Φ upper n).exists_fringeCoeff_anchor,
    fun upper K => SlowChargeFactors.exists_slowCharge_truncation hs₀ (Φ upper) K,
    fun upper n _ jQ jq κ => (Φ upper n).formalCoeff_analytic hr jQ jq κ,
    fun upper n _ => (Φ upper n).exists_formalCoeff_bound hr,
    fun upper n _ => (Φ upper n).exists_fringeCoeff_innerFormal hr hθ₀,
    fun upper n _ jQ α => (Φ upper n).infiniteCoeff_analytic hr jQ α,
    fun upper n _ => (Φ upper n).exists_fringeCoeff_infinite hr hθ₀,
    fun upper n _ α => (Φ upper n).exists_infiniteCoeff_formal hr hθ₀ α⟩

end Hilbert16.AdditiveA
