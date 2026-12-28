import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ChargeSeries
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Definitions for the charge description of the continued damped passage

The split of `exists_additiveA_chargeBase` (`Pending/ChargeBase.lean`) follows the residual
model (`AdditiveB/ChargeBaseFlow.lean`, `AdditiveB/Pending/ChargeBaseSlow.lean`): the continued
passage is expanded in the transfer charge, the charge coefficients are decomposed into slow
primitives, and the two are glued into a charge description.

* `additiveAChargeFraction`, `additiveAChargeTheta0`, `additiveAChargeSlope0`,
  `additiveAChargeAngle0`: the room fraction and the clock rooms of the description;
* `additiveAChargeCoefficient`: the `n`-th charge coefficient `tₙ(x_out) Uⁿ` of the conjugacy
  formula at the frozen moduli `‖q‖, 2 ‖Q‖` with the canonical slope primitive
  (`framedPassage_chargeSeries`); in the damped model the charge enters the conjugacy formula
  only through the linear coordinate `P U`, so the charge is an independent variable of the
  final fiber transform and its coefficients are explicit (the dummy-charge construction of
  the residual model, `06-additive.tex:1147–1160`, is not needed);
* `AdditiveASlowChargeParts`: the slow primitive decomposition of these coefficients (the
  conclusion of the leaf `exists_additiveA_slow_primitives_of_charge_coeffs`).

Source: `06-additive.tex:1065–1089,1147–1208,1279–1434`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The room fraction of the charge description: the fraction of the continued passage, so
that every point of the description's rooms lies in a passage room
(`passageRoom_of_mem`). -/
def additiveAChargeFraction (D : AdditiveARoomData) : ℝ := passageFraction D

/-- The threshold of the clock rooms of the description. -/
def additiveAChargeTheta0 {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} {P : AdditiveACommonPrimitives A} {c' θ : ℝ}
    (Φ : AdditiveAComplexPassage P c' θ) : ℝ :=
  Φ.threshold + 2

/-- The slope of the clock rooms of the description. -/
def additiveAChargeSlope0 {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} {P : AdditiveACommonPrimitives A} {c' θ : ℝ}
    (Φ : AdditiveAComplexPassage P c' θ) : ℝ :=
  max 1 Φ.slope + 1

/-- The angle of the clock rooms of the description: half the smaller of the passage angle
and the angle `tilt / 64` of the passage rooms (`PassageRoom.angle_le`). -/
def additiveAChargeAngle0 {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} {P : AdditiveACommonPrimitives A} {c' θ : ℝ}
    (Φ : AdditiveAComplexPassage P c' θ) : ℝ :=
  min Φ.angle (L.geometry.tilt / 64) / 2

/-- The `n`-th charge coefficient of the conjugacy formula: the `n`-th fiber coefficient of the
lateral construction at the output endpoint times the `n`-th power of the transported linear
coordinate, at the frozen moduli `‖q‖, 2 ‖Q‖` with the canonical slope primitive.
Source: `06-additive.tex:1065–1078`. -/
def additiveAChargeCoefficient {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) (n : ℕ) (q Q : ℂ) (y : AdditiveABoundedPoint S) : ℂ :=
  L.coefficient upper ‖q‖ (2 * ‖Q‖)
      (passagePoint S (q, Q, y) (passageOut S q (inverseAction (q, y.1, Q)))) n *
    passageLinearInput L upper ‖q‖ (2 * ‖Q‖) (canonicalPrimitive L upper ‖q‖ (2 * ‖Q‖))
      (q, Q, y) ^ n

/-- The slow primitive decomposition of the charge coefficients `additiveAChargeCoefficient` on
the wide clock rooms `(θ₀, s₀, α₀)` and the bounded room of fraction `7/4` (imaginary bound
`κ` on the correction): the fields of a charge description with spread `2` and radius `2 r`
(`r = additiveAChargeRadius d`, `d = additiveASlowDenominator S`), the fringe stable under
neighbouring finite anchors, and the truncated charge sum of the coefficients approximated by
the fringe sum up to the charge remainder and an exponentially small error.
Source: `06-additive.tex:729–960,970–976,1162–1208,1279–1434`. -/
def AdditiveASlowChargeParts {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A)
    (c' θ₀ s₀ α₀ κ : ℝ) {a : ℕ} {K : ScalarKernel a} (C : AdditiveACertificate K S) : Prop :=
  let d := additiveASlowDenominator S
  let r := additiveAChargeRadius d
  let room := additiveAChargeRoom C κ
    (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
    (7 / 4 * (c' * P.parameterRadius))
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
            constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖))) ∧
    (∀ (upper : Bool) n π κ',
      AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => boundedFormal upper n π κ' p.1 p.2)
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
            constant * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N)

end Hilbert16.AdditiveA
