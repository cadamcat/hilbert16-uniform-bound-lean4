import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Atoms
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomsExpansion
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyTaylor
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.FringeTerm
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Slow expansions of the residual charge coefficients at their own budget -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveAClockRoom additiveInnerRoom chargeArguments chargePower
  chargeFringeSum chargeFringeTerm chargeSeries chargeProfileSum chargeBoundedTerm inverseAction)
open scoped BigOperators

/-- Slow expansions of every residual charge coefficient on both lateral determinations, linked to the Cauchy
coefficient of order `n` of the dummy flow of budget `n`.
Source: `06-additive.tex:729–1020,1090–1196,1279–1365`. -/
theorem exists_slowChargeExpansionB_diag
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (hθC : additiveBChargeTheta' θ Pc ≤ C.threshold)
    (hamp : C.amplitude ≤ c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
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
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    ∃ E : ∀ upper n, SlowChargeExpansion d r θ₀ α₀ room upper,
      ∀ (upper : Bool) (n : ℕ), ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
        ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
        ∃ T_link decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
        ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T_link < ‖Q‖ →
          ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
          ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
            ‖coeff upper n n R q Q (additiveBComplexBounded C w) -
                chargeFringeTerm d (E upper n).prefactors (E upper n).fringe J R q Q w‖ ≤
              constant * Real.exp (-(decay * ‖Q‖)) := by
  intro d r θ₀ s₀ α₀ room _ _ _ _ _ _
  have hat := exists_dummyCoeff_atoms P hc' hcc Pc C hθC hamp hin hpar T_cut_dummy u_dummy coeff hcoeff_def
    hdummy_flow
  have hd : 0 < d := additiveBDenominator_pos S
  have hr : Hilbert16.AdditiveA.additiveAChargeRadius d ≤ r := le_of_eq rfl
  have hθ₁ : 1 ≤ θ₀ := le_trans (by norm_num) (le_max_left 3 Pc.threshold)
  choose cnt At hlink using hat
  refine ⟨fun upper n => ⟨cnt upper n, fun k => (At upper n k).term⟩, fun upper n => ?_⟩
  exact expansion_of_atoms hd hr hθ₁ (At upper n) (hlink upper n)


end Hilbert16.AdditiveB
