import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBoundedInfinite
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore
import Hilbert16.AdditiveB.Pending.ChargeRoomOpen
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The slow primitive decomposition of the charge coefficients
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveAClockRoom additiveInnerRoom chargeArguments chargePower
  chargeFringeSum chargeFringeTerm chargeSeries chargeProfileSum chargeBoundedTerm inverseAction)
open scoped BigOperators

/-- Steps (f)–(h): the slow primitive decomposition (`prefactors`, `fringe`, `formal`, `infinite`,
`boundedPrefactors`, `boundedFormal`) of the Cauchy charge coefficients `coeff`: analytic and
Gevrey fringe coefficients stable under neighbouring finite anchors, optimal `Q⁻¹` truncation with
error `e^{-decay ‖Q‖}`, the anchor retirements (`inner_formal`, `infinite_anchor`,
`infinite_formal`, `formal_bound`), and the bounded inner clock transition at every positive order.
Source: `06-additive.tex:729–960,970–976,1162–1208,1279–1434`. -/
theorem exists_additiveB_slow_primitives_of_cauchy_coeffs
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (hθC : additiveBChargeTheta' θ Pc ≤ C.threshold)
    (hamp : C.amplitude ≤ c' *
      min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius))
    (hin : C.inputRadius ≤ c' * P.ordinaryRadius)
    (hpar : C.parameterSlack ≤ c' * P.ordinaryRadius)
    (T_cut_dummy : Bool → ℕ → ℝ)
    (u_dummy : Bool → ℕ → ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ → ℝ → ℂ)
    (coeff : Bool → ℕ → ℕ → ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ)
    (hcoeff_def : ∀ (upper : Bool) (K_budget n : ℕ) (R : ℝ) (q Q : ℂ)
      (y : AdditiveBBoundedPoint S),
      coeff upper K_budget n R q Q y =
        cauchyTaylorCoeff (dummyRadius T K_budget Q)
          (dummyEndpointValue T K_budget upper R q Q y (u_dummy upper K_budget R q Q y)) n)
    (hdummy_flow : ∀ (upper : Bool) (K_budget : ℕ) (q Q : ℂ),
      (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc)
        (additiveBChargeAngle0 Pc) upper →
      T_cut_dummy upper K_budget < ‖Q‖ →
      ∀ y ∈ additiveBBoundedBox S
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)),
      ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
        IsDummyTruncatedFlow T K_budget upper R q Q y (u_dummy upper K_budget R q Q y)) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    ∃ (prefactors : Bool → ℕ → Finset (ℤ × ℤ × ℕ × ℕ))
      (fringe : Bool → ℕ → ℤ × ℤ × ℕ × ℕ → ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
      (formal : Bool → ℕ → ℤ × ℤ × ℕ × ℕ → ℕ → ℕ → (Fin 5 → ℕ) → ComplexSpace a → ℂ)
      (infinite : Bool → ℕ → ℤ × ℤ × ℕ × ℕ → ℕ → (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) →
        ComplexSpace a → ℂ)
      (boundedPrefactors : Bool → ℕ → Finset (ℤ × ℕ))
      (boundedFormal : Bool → ℕ → ℤ × ℕ → (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ),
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
                  coeff upper K_budget n R q Q (additiveBComplexBounded C w)) -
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
              constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖))) ∧
      (∀ (upper : Bool) n π κ,
        AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => boundedFormal upper n π κ p.1 p.2)
          (additiveInnerRoom θ₀ α₀ upper ×ˢ room)) ∧
      (∀ (upper : Bool) n (B : ℝ) (N : ℕ), 0 < N → ∃ proportion₀ : ℝ,
        0 < proportion₀ ∧ ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
        ∃ T_bd constant : ℝ, 0 < constant ∧
        ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → ‖q‖ ≤ B → T_bd < ‖Q‖ →
          ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
          ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
            ‖chargeFringeTerm d (prefactors upper n) (fringe upper n) J R q Q w -
                chargeBoundedTerm d N (boundedPrefactors upper n)
                  (boundedFormal upper n) q Q w‖ ≤
              constant * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N) := by
  intro d r θ₀ s₀ α₀ room
  obtain ⟨prefactors, fringe, formal, infinite, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    exists_additiveB_slow_core_of_cauchy_coeffs P hc' hcc Pc C hθC hamp hin hpar T_cut_dummy
      u_dummy coeff hcoeff_def hdummy_flow
  have hroom : IsOpen room := isOpen_additiveBChargeRoom C _ _ _
  have hbd := fun upper =>
    Hilbert16.AdditiveA.exists_chargeBounded_transition_of_infinite (s₀ := s₀)
      (additiveBDenominator_pos S) (one_le_additiveBChargeTheta0 Pc) (le_of_eq rfl)
      (by norm_num : (8 : ℝ) < 128) hroom (prefactors upper) (fringe upper) (formal upper)
      (infinite upper) (h2 upper) (h5 upper) (h6 upper) (h8 upper) (h9 upper) (h10 upper)
  choose bP bF hbP1 hbP2 using hbd
  exact ⟨prefactors, fringe, formal, infinite, bP, bF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    hbP1, hbP2⟩

end Hilbert16.AdditiveB
