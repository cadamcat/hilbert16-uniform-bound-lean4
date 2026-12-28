import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlow
import Hilbert16.AdditiveB.Pending.ChargeCoreFractionFacts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The charge description of the continued residual passage

Source: `06-additive.tex:1090–1208` (residual expansion), `:1279–1434` (retirements),
`:729–960` (slow primitives and their anchors).
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveAClockRoom additiveInnerRoom chargeArguments chargePower
  chargeFringeSum chargeFringeTerm chargeSeries chargeProfileSum chargeBoundedTerm inverseAction)
open scoped BigOperators

/-- Steps (e)–(h): Dummy-`P` Cauchy extraction, slow primitive assembly of the charge coefficients,
anchor retirements (`infinite`, `formal`), and bounded inner clock transition (`boundedPrefactors`,
`boundedFormal`) for the complexified passage `Pc`.
Source: `06-additive.tex:729–960, 1147–1208, 1279–1434`. -/
theorem exists_additiveB_slow_charge_description
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (hθC : additiveBChargeTheta' θ Pc ≤ C.threshold)
    (hamp : C.amplitude ≤ c' *
      min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius))
    (hin : C.inputRadius ≤ c' * P.ordinaryRadius)
    (hpar : C.parameterSlack ≤ c' * P.ordinaryRadius) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    ∃ B : AdditiveChargeDescription d (2 * r) (additiveWideClockRoom θ₀ s₀ α₀)
      (additiveInnerRoom θ₀ α₀) room 2 128 (additiveBChargeBase Pc C), B.FringeAnchorStable := by
  classical
  have hbox_mono : ∀ {y : AdditiveBBoundedPoint S},
      y ∈ additiveBBoundedBox S
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)) →
      y ∈ additiveBBoundedBox S
        (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)) := by
    rintro y ⟨hδ, hχ, he, hd, hz, hη⟩
    have hm_le : 7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)) ≤
      7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hc'.le) (by norm_num)
    exact ⟨hδ.trans_le hm_le, hχ.trans_le hm_le, he.trans_le hm_le, hd.trans_le hm_le, hz, hη⟩
  have hcc₀ : c' ≤ additiveBChargeRoomFraction (additiveBRoomData S) :=
    hcc.trans (additiveBChargeCoreFraction_spec.2.1 _)
  have hcauchy_all := fun (upper : Bool) (K_budget : ℕ) =>
    exists_additiveB_cauchy_charge_expansion P hc' hcc₀ Pc upper K_budget
  choose T_cut₁ C₁ u_dummy coeff hC₁ hcoeff_def hcauchy using hcauchy_all
  obtain ⟨prefactors, fringe, formal, infinite, boundedPrefactors, boundedFormal,
    hfringe_an, hfringe_gev, hanchor, hfringe_trunc, hformal_an, hformal_bd, hinner_formal,
    hinfinite_an, hinfinite_anchor, hinfinite_formal, hbounded_an, hbounded_trans⟩ :=
    exists_additiveB_slow_primitives_of_cauchy_coeffs P hc' hcc Pc C hθC hamp hin hpar
      T_cut₁ u_dummy coeff hcoeff_def
      (fun upper K_budget q Q hqQ hQ y hy R hR1 hR2 =>
        (hcauchy upper K_budget q Q hqQ hQ y (hbox_mono hy) R hR1 hR2).1)
  refine ⟨{
    prefactors := prefactors
    fringe := fringe
    fringe_analytic := hfringe_an
    fringe_gevrey := hfringe_gev
    fringe_remainder := ?_
    formal := formal
    formal_analytic := hformal_an
    formal_bound := hformal_bd
    inner_formal := hinner_formal
    infinite := infinite
    infinite_analytic := hinfinite_an
    infinite_anchor := hinfinite_anchor
    infinite_formal := hinfinite_formal
    boundedPrefactors := boundedPrefactors
    boundedFormal := boundedFormal
    boundedFormal_analytic := hbounded_an
    bounded_transition := hbounded_trans
  }, hanchor⟩
  intro upper K_budget
  obtain ⟨proportion₀, hprop₀, htrunc⟩ := hfringe_trunc upper K_budget
  refine ⟨proportion₀, hprop₀, ?_⟩
  intro proportion hprop_pos hprop_le
  obtain ⟨T_trunc, decay, C_trunc, hdecay, hC_trunc, htrunc_bd⟩ :=
    htrunc proportion hprop_pos hprop_le
  let T_all : ℝ := max (T_cut₁ upper K_budget) T_trunc
  let C_all : ℝ := max (C₁ upper K_budget) C_trunc
  have hC_all : 0 < C_all := lt_of_lt_of_le (hC₁ upper K_budget) (le_max_left _ _)
  refine ⟨T_all, decay, C_all, hdecay, hC_all, ?_⟩
  intro q Q hqQ hQ w hw R hR1 hR2 hqR J hJ1 hJ2
  have hQ₁ : T_cut₁ upper K_budget < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hQ
  have hQ₂ : T_trunc < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hQ
  have hw_box : additiveBComplexBounded C w ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)) := hbox_mono hw
  have h_part₁ :=
    (hcauchy upper K_budget q Q hqQ hQ₁ (additiveBComplexBounded C w) hw_box R hR1 hR2).2
  have h_part₂ := htrunc_bd q Q hqQ hQ₂ w hw R hR1 hR2 hqR J hJ1 hJ2
  have h1Q : 1 ≤ 1 + ‖Q‖ := by linarith [norm_nonneg Q]
  have hpow₁ : (1 + ‖Q‖) ^ (C₁ upper K_budget) ≤ (1 + ‖Q‖) ^ C_all :=
    Real.rpow_le_rpow_of_exponent_le h1Q (le_max_left _ _)
  have hC₁_le : C₁ upper K_budget / 2 ≤ C_all := by
    have hle : C₁ upper K_budget ≤ C_all := le_max_left _ _
    linarith [hC₁ upper K_budget]
  have hC₂_le : C_trunc ≤ C_all := le_max_right _ _
  have h_le₁ :
      (C₁ upper K_budget / 2) * (1 + ‖Q‖) ^ (C₁ upper K_budget) *
          ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1) ≤
        C_all * (1 + ‖Q‖) ^ C_all * ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul hC₁_le hpow₁
      (Real.rpow_nonneg (by positivity) _) hC_all.le
  have h_le₂ :
      C_trunc * Real.exp (-(decay * ‖Q‖)) ≤ C_all * Real.exp (-(decay * ‖Q‖)) :=
    mul_le_mul_of_nonneg_right hC₂_le (Real.exp_pos _).le
  change ‖Pc.output q Q (additiveBComplexBounded C w) -
      chargeFringeSum (additiveBDenominator S) (prefactors upper) (fringe upper) K_budget J R q Q w‖ ≤ _
  calc ‖Pc.output q Q (additiveBComplexBounded C w) -
        chargeFringeSum (additiveBDenominator S) (prefactors upper) (fringe upper)
          K_budget J R q Q w‖
      ≤ ‖Pc.output q Q (additiveBComplexBounded C w) -
          ∑ n ∈ Finset.range (K_budget + 1),
            Complex.exp (-(n : ℂ) * (Q - q)) *
              coeff upper K_budget n R q Q (additiveBComplexBounded C w)‖ +
        ‖(∑ n ∈ Finset.range (K_budget + 1),
            Complex.exp (-(n : ℂ) * (Q - q)) *
              coeff upper K_budget n R q Q (additiveBComplexBounded C w)) -
          chargeFringeSum (additiveBDenominator S) (prefactors upper) (fringe upper)
            K_budget J R q Q w‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (C₁ upper K_budget / 2) * (1 + ‖Q‖) ^ (C₁ upper K_budget) *
          ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1) +
        C_trunc * Real.exp (-(decay * ‖Q‖)) :=
        add_le_add h_part₁ h_part₂
    _ ≤ C_all * (1 + ‖Q‖) ^ C_all * ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1) +
        C_all * Real.exp (-(decay * ‖Q‖)) :=
        add_le_add h_le₁ h_le₂
    _ = C_all * ((1 + ‖Q‖) ^ C_all * ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1) +
        Real.exp (-(decay * ‖Q‖))) := by ring

/-- From the continued residual passage: uniform rooms, a denominator and a radius, such that for
every fitting certificate the continued passage, read on the certificate's complex ambient
points, has a charge description on the wide clock rooms with spread `2` and radius `2r`, on the
bounded room of fraction `7/4` of the certificate fraction, stable under neighbouring finite
anchors.
Source: `06-additive.tex:780–781,1090–1208,1279–1434`. -/
theorem exists_additiveB_chargeBase : ∃ c : AdditiveBRoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
      {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ},
      0 < c' → c' ≤ c (additiveBRoomData S) → ∀ Pc : AdditiveBComplexPassage P c' θ,
      ∃ (θ' θ₀ s₀ α₀ r : ℝ) (d : ℕ), θ ≤ θ' ∧ Pc.threshold ≤ θ₀ ∧ Pc.slope ≤ s₀ ∧ 0 < α₀ ∧
        α₀ ≤ Pc.angle ∧ 0 < d ∧ 0 < r ∧
        (∀ (upper : Bool) (q Q : ℂ), (q, Q) ∈ additiveAClockRoom θ₀ s₀ α₀ upper →
          chargeArguments d q Q ∈ Metric.ball 0 (r / 2)) ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveBCertificate K S), θ' ≤ C.threshold →
          C.amplitude ≤ c' *
            min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
              (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) →
          C.inputRadius ≤ c' * P.ordinaryRadius →
          C.parameterSlack ≤ c' * P.ordinaryRadius →
          ∃ B : AdditiveChargeDescription d (2 * r) (additiveWideClockRoom θ₀ s₀ α₀)
            (additiveInnerRoom θ₀ α₀)
            (additiveBChargeRoom C
              (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
                (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
              (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))) 2 128
            (additiveBChargeBase Pc C), B.FringeAnchorStable := by
  refine ⟨additiveBChargeCoreFraction, additiveBChargeCoreFraction_spec.1, ?_⟩
  intro S T A P c' θ hc' hcc Pc
  let d := additiveBDenominator S
  let r := additiveBChargeRadius d
  let θ₀ := additiveBChargeTheta0 Pc
  let θ' := additiveBChargeTheta' θ Pc
  let s₀ := additiveBChargeSlope0 S Pc
  let α₀ := additiveBChargeAngle0 Pc
  have hd : 0 < d := additiveBDenominator_pos S
  have hr : 0 < r := additiveBChargeRadius_pos d
  refine ⟨θ', θ₀, s₀, α₀, r, d,
    le_additiveBChargeTheta' Pc,
    threshold_le_additiveBChargeTheta0 Pc,
    slope_le_additiveBChargeSlope0 Pc,
    additiveBChargeAngle0_pos Pc,
    additiveBChargeAngle0_le_angle Pc,
    hd, hr,
    fun upper q Q hqQ => additiveB_chargeArguments_mem_ball hd (one_le_additiveBChargeTheta0 Pc)
      upper hqQ,
    ?_⟩
  intro a K C hθC hamp hin hpar
  exact exists_additiveB_slow_charge_description P hc' hcc Pc C hθC hamp hin hpar

end Hilbert16.AdditiveB
