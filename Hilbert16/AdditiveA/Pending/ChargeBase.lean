import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlow
import Hilbert16.AdditiveA.Pending.ChargeCoreFractionFacts
import Hilbert16.AdditiveA.Pending.ChargeDescriptionParts
import Hilbert16.AdditiveA.Pending.ChargeEndpoint
import Hilbert16.AdditiveA.Pending.ChargeExpansion
import Hilbert16.AdditiveA.Pending.ChargeLinearInput
import Hilbert16.AdditiveA.Pending.ChargeRooms
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The charge description of the continued damped passage

Source: `06-additive.tex:1065–1089,1173–1208` (charge expansion), `:1279–1434` (retirements),
`:729–960` (slow primitives and their anchors).
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveB (AdditiveChargeDescription)

/-- From the continued damped passage: uniform rooms such that for every fitting certificate the
continued passage, read on the certificate's complex ambient points, has a charge description on
the wide clock rooms with spread `2` and radius `2 r` (`r = additiveAChargeRadius d`, `d` the
common denominator of the slow exponents), on the charge room of fraction `7/4`, stable under
neighbouring finite anchors.
Source: `06-additive.tex:780–781,1065–1089,1173–1208,1279–1434`. -/
theorem exists_additiveA_chargeBase :
    ∃ c : AdditiveARoomData → ℝ, (∀ D, 0 < c D) ∧
      ∀ {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
        {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) {c' θ : ℝ},
        0 < c' → c' ≤ c (additiveARoomData S) → ∀ Φ : AdditiveAComplexPassage P c' θ,
        ∃ (θ' θ₀ s₀ α₀ : ℝ), θ ≤ θ' ∧ Φ.threshold ≤ θ₀ ∧ max 1 Φ.slope ≤ s₀ ∧
          0 < α₀ ∧ α₀ ≤ Φ.angle ∧
          ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveACertificate K S), θ' ≤ C.threshold →
            C.amplitude ≤ c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt →
            C.parameterSlack ≤ c' * P.parameterRadius →
            ∃ B : AdditiveChargeDescription (additiveASlowDenominator S)
              (2 * additiveAChargeRadius (additiveASlowDenominator S))
              (additiveWideClockRoom θ₀ s₀ α₀) (additiveInnerRoom θ₀ α₀)
              (additiveAChargeRoom C (3 / 4 * Φ.deviation)
                (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
                (7 / 4 * (c' * P.parameterRadius))) 2 128
              (additiveAChargeBase Φ C), B.FringeAnchorStable := by
  refine ⟨additiveAChargeCoreFraction, additiveAChargeCoreFraction_spec.1, ?_⟩
  intro S L A P c' θ hc' hcc Φ
  have hcc₀ : c' ≤ additiveAChargeFraction (additiveARoomData S) :=
    hcc.trans (additiveAChargeCoreFraction_spec.2.1 _)
  obtain ⟨hθ₀, hθ₀L, hs₀, hs₀1, hα₀, hα₀Φ, hα₀t⟩ := additiveAChargeRooms_spec.2 Φ
  refine ⟨θ, additiveAChargeTheta0 Φ, additiveAChargeSlope0 Φ, additiveAChargeAngle0 Φ,
    le_rfl, hθ₀, hs₀, hα₀, hα₀Φ, ?_⟩
  intro a K C _ _ _
  exact additiveA_charge_description_of_parts Φ C
    (fun upper K_budget => additiveA_charge_expansion P hc' hcc₀ Φ C
      (fun _ _ _ _ hqQ hδ hδim =>
        additiveAComplexPassage_endpoint_eq_inverseAction P hc' hcc₀ Φ hqQ hδ hδim)
      (norm_passageLinearInput_le L) upper K_budget)
    (exists_additiveA_slow_primitives_of_charge_coeffs P hc' hcc hθ₀L hs₀1 hα₀ hα₀t
      (mul_pos (by norm_num) Φ.deviation_positive) C)

end Hilbert16.AdditiveA
