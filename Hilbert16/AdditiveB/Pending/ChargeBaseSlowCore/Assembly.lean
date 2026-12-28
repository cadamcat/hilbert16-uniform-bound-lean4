import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.FormalAnalytic
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.FormalBound
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.FringeAnalytic
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.FringeAnchor
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.FringeBound
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InfiniteAnalytic
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InfiniteAnchor
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InfiniteFormal
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerExpansion
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Truncation
import Hilbert16.Blueprint.Controls
/-!
# The residual slow core from slow expansions of the charge coefficients

Given a slow expansion of every charge on both lateral determinations whose fringe terms approximate the charge
coefficients `F K n` (`n ≤ K`) up to `e^{-c ‖Q‖}`, the prefactors, fringe, formal and infinite-anchor coefficients
of the expansions (`Defs.lean`) satisfy the ten fields of the residual slow core.
Source: `06-additive.tex:1005–1020,1162–1208,1279–1365`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom chargeArguments chargeFringeSum chargeFringeTerm chargeSeries
  chargeProfileSum)
open scoped BigOperators

/-- The ten fields of the residual slow core from slow expansions of the charge coefficients `F`. -/
theorem slow_core_of_expansions {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    (hr : 0 < r) (hθ₀ : 1 ≤ θ₀) (hs₀ : 0 ≤ s₀)
    {F : Bool → ℕ → ℕ → ℝ → ℂ → ℂ → ComplexSpace a → ℂ}
    (E : ∀ upper n, SlowChargeExpansion d r θ₀ α₀ room upper)
    (hlink : ∀ (upper : Bool) (K n : ℕ), n ≤ K → ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
          ‖F upper K n R q Q w - chargeFringeTerm d (E upper n).prefactors (E upper n).fringe J R q Q w‖ ≤
            constant * Real.exp (-(decay * ‖Q‖))) :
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
                Complex.exp (-(n : ℂ) * (Q - q)) * F upper K_budget n R q Q w) -
              chargeFringeSum d (prefactors upper) (fringe upper) K_budget J R q Q w‖ ≤
              C_trunc * Real.exp (-(decay * ‖Q‖))) ∧
      (∀ (upper : Bool) n π jQ jq κ, AnalyticOnNhd ℂ (formal upper n π jQ jq κ) room) ∧
      (∀ (upper : Bool) n π, ∃ G : ℝ, 0 < G ∧
        ∀ (jQ jq : ℕ) (κ : Fin 5 → ℕ), ∀ w ∈ room,
          ‖formal upper n π jQ jq κ w‖ ≤
            G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
              (2 * (2 * r)) ^ (∑ i, κ i)) ∧
      (∀ (upper : Bool) n π, ∃ G proportion₀ : ℝ, 0 < G ∧ 0 < proportion₀ ∧
        ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
        ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
        ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
          q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball 0 (2 * r) →
          w ∈ room → ‖ζ 0‖ ^ d * R < 128 * ‖q‖ →
            ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
            ‖fringe upper n π jQ R q ζ w -
                ∑ jq ∈ Finset.range J,
                  chargeSeries (fun κ => formal upper n π jQ jq κ w) ζ * q⁻¹ ^ jq‖ ≤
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
  ⟨fun upper n => (E upper n).prefactors,
    fun upper n => (E upper n).fringe,
    fun upper n => (E upper n).formal,
    fun upper n => (E upper n).infinite,
    fun upper n π j R => (E upper n).fringe_analytic π j R,
    fun upper n π => (E upper n).exists_fringe_bound π,
    fun upper n π => (E upper n).exists_fringe_anchor π,
    fun upper K => exists_slowExpansion_truncation hs₀ E hlink upper K,
    fun upper n π jQ jq κ => (E upper n).formal_analytic hr π jQ jq κ,
    fun upper n π => (E upper n).exists_formal_bound hr π,
    fun upper n π => (E upper n).exists_fringe_innerFormal hr hθ₀ π,
    fun upper n π jQ α => (E upper n).infinite_analytic hr π jQ α,
    fun upper n π => (E upper n).exists_fringe_infinite hr hθ₀ π,
    fun upper n π α => (E upper n).exists_infinite_formal hr hθ₀ π α⟩

end Hilbert16.AdditiveB
