import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.BoxMono
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.Basic
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.CauchyEval
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyInitial
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyMirror
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerParam
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerParamComp
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerParamDeriv
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerParamInverse
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerTransformZero
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerParam
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerPointMem
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerWorking
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualPureLeft
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Actual
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowState
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Entry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Public room bounds and tightened pure-left inverse factor

Public room/profile helpers and construction of the pure-left initial state `I_H0` as a
`SlowChargeInner` factor staying within `P.ordinaryRadius / 8` of `S.stateCenter`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom additiveAChargeRadius InnerValid SlowChargeInner
  SlowChargeInnerLink chargeArguments chargePower chargePrefactor inverseAction)
open scoped BigOperators

/-! ### 1. Public mirrors of room factors, radius bounds, and fast-profile bounds -/

/-- Public mirror of the slow-profile growth factor along the passage path. -/
def roomSlowPathFactor_pub (D : AdditiveBRoomData) : ℝ :=
  1 + ∑ j : Fin D.slow.count, Real.rpow 3 |((D.slow.exponent j : ℚ) : ℝ)|

/-- Public mirror of the slow-profile anchor-scaling factor at `16 * R ≤ 128 * ‖Q‖`. -/
def roomSlowAnchorFactor_pub (D : AdditiveBRoomData) : ℝ :=
  1 + ∑ j : Fin D.slow.count, Real.rpow 128 |((D.slow.exponent j : ℚ) : ℝ)|

/-- Public mirror of the right fast-profile factor at the outer endpoint. -/
def roomOuterRightFactor_pub (D : AdditiveBRoomData) : ℝ :=
  1 + ∑ j : Fin D.right.count, Real.rpow 2 |((D.rightPower j : ℚ) : ℝ)|

/-- Public mirror of the fast-profile sup and speed-integral factor along the action path. -/
def roomFastPathFactor_pub (D : AdditiveBRoomData) : ℝ :=
  1 + 36 * (1 + passageMargin D) +
    (∑ j : Fin D.left.count,
      36 * (4 : ℝ) ^ (Nat.ceil |((D.leftPower j : ℚ) : ℝ)|) *
        ((Nat.ceil |((D.leftPower j : ℚ) : ℝ)| + 2).factorial : ℝ)) +
    (∑ j : Fin D.right.count,
      36 * (4 : ℝ) ^ (Nat.ceil |((D.rightPower j : ℚ) : ℝ)|) *
        ((Nat.ceil |((D.rightPower j : ℚ) : ℝ)| + 2).factorial : ℝ))

theorem additiveBChargeRoomFraction_eq_pub (D : AdditiveBRoomData) :
    additiveBChargeRoomFraction D =
      min (1 / 4096)
        (1 / (2048 *
          (roomSlowPathFactor_pub D + roomSlowAnchorFactor_pub D + roomOuterRightFactor_pub D +
            roomFastPathFactor_pub D) *
          (1 + max 0 D.boundRatio))) :=
  rfl

theorem roomFactors_pos_pub (D : AdditiveBRoomData) :
    1 ≤ roomSlowPathFactor_pub D ∧ 1 ≤ roomSlowAnchorFactor_pub D ∧
      1 ≤ roomOuterRightFactor_pub D ∧ 1 ≤ roomFastPathFactor_pub D := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold roomSlowPathFactor_pub
    have h : 0 ≤ ∑ j : Fin D.slow.count, Real.rpow 3 |((D.slow.exponent j : ℚ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by norm_num) _
    linarith
  · unfold roomSlowAnchorFactor_pub
    have h : 0 ≤ ∑ j : Fin D.slow.count, Real.rpow 128 |((D.slow.exponent j : ℚ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by norm_num) _
    linarith
  · unfold roomOuterRightFactor_pub
    have h : 0 ≤ ∑ j : Fin D.right.count, Real.rpow 2 |((D.rightPower j : ℚ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by norm_num) _
    linarith
  · unfold roomFastPathFactor_pub
    have hM : 0 ≤ passageMargin D := by
      unfold passageMargin
      have h1 : 0 ≤ ∑ j, |((D.leftPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h2 : 0 ≤ ∑ j, |((D.rightPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hL : 0 ≤ ∑ j : Fin D.left.count,
        36 * (4 : ℝ) ^ (Nat.ceil |((D.leftPower j : ℚ) : ℝ)|) *
          ((Nat.ceil |((D.leftPower j : ℚ) : ℝ)| + 2).factorial : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hR : 0 ≤ ∑ j : Fin D.right.count,
        36 * (4 : ℝ) ^ (Nat.ceil |((D.rightPower j : ℚ) : ℝ)|) *
          ((Nat.ceil |((D.rightPower j : ℚ) : ℝ)| + 2).factorial : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith

theorem additiveBChargeRoomFraction_le_inv4096_pub (D : AdditiveBRoomData) :
    additiveBChargeRoomFraction D ≤ 1 / 4096 :=
  min_le_left _ _

/-- The passage-geometry threshold appearing in `dummyFlow_regular`, `dummyFlow_initial`,
`dummyFlow_recursion`, and `dummyFlow_endpoint`. -/
def passageCut (S : AdditiveBSpec) {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} {P : AdditiveBCommonPrimitives A} {c' θ : ℝ}
    (Pc : AdditiveBComplexPassage P c' θ) : ℝ :=
  max (128 * (passageMargin (additiveBRoomData S) + 1) ^ 2 + 64)
    (Real.exp (16 * (passageMargin (additiveBRoomData S) + 1) / additiveBChargeAngle0 Pc))

theorem additiveBChargeRadius_ge_sixteen (d : ℕ) :
    16 ≤ additiveBChargeRadius d := by
  unfold additiveBChargeRadius
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  linarith

theorem additiveBChargeCoreFraction_le_roomFraction (D : AdditiveBRoomData) :
    additiveBChargeCoreFraction D ≤ additiveBChargeRoomFraction D := by
  unfold additiveBChargeCoreFraction
  have hr : 1 ≤ 8 * additiveBChargeRadius (additiveBRoomDenominator D) := by
    have := additiveBChargeRadius_ge_sixteen (additiveBRoomDenominator D)
    linarith
  have hpow : 1 ≤ (8 * additiveBChargeRadius (additiveBRoomDenominator D)) ^
      (additiveBRoomDenominator D * (1 + additiveBRoomExponentBound D)) :=
    one_le_pow₀ hr
  exact div_le_self (additiveBChargeRoomFraction_pos D).le hpow

theorem additiveBChargeCoreFraction_le_inv4096 (D : AdditiveBRoomData) :
    additiveBChargeCoreFraction D ≤ 1 / 4096 :=
  (additiveBChargeCoreFraction_le_roomFraction D).trans
    (additiveBChargeRoomFraction_le_inv4096_pub D)

theorem commonRadii_bounds {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) :
    8 * P.ordinaryRadius < A.formal.ordinaryRadius ∧
    4 * P.ordinaryRadius < residualStateRadius A ∧
    8 * P.profileRadius < A.formal.profileRadius ∧
    64 * P.profileRadius < T.profileRadius ∧
    64 * P.ordinaryRadius < T.parameterRadius ∧
    64 * P.ordinaryRadius < T.stateRadius ∧
    2 * A.formal.fastRadius < T.fastRadius := by
  have hp1 := P.profile_inside
  have hp2 := A.formal.profileRoom
  have ho1 := P.ordinary_inside
  have ho2 := (lt_min_iff.mp A.formal.ordinaryRoom).1
  have ho3 := (lt_min_iff.mp A.formal.ordinaryRoom).2
  have hres : 4 * P.ordinaryRadius < residualStateRadius A := by
    unfold residualStateRadius
    linarith
  exact ⟨ho1, hres, hp1, by linarith, by linarith, by linarith, A.formal.fastRoom⟩

theorem chargeRoom_to_boundedBox_full {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' : ℝ}
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    {w : ComplexSpace a}
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))) :
    additiveBComplexBounded C w ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)) :=
  hw

theorem chargeRoom_to_boundedBox {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    {w : ComplexSpace a}
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))) :
    additiveBComplexBounded C w ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)) := by
  refine additiveBBoundedBox_mono S ?_ le_rfl le_rfl hw
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hc'.le) (by norm_num)

theorem boundedPoint_radii_bounds {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    {y : AdditiveBBoundedPoint S}
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))) :
    ‖y.1‖ < 1 / 1024 ∧
    ‖y.1‖ < T.geometry.tilt / 1000 ∧
    ‖y.2.1‖ < 7 / 4 * c' * P.profileRadius ∧
    ‖y.2.2.1‖ < 7 / 4 * c' * (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) ∧
    ‖y.2.2.1‖ < A.formal.fastRadius / 8 ∧
    ‖y.2.2.1‖ < T.fastRadius ∧
    ‖y.2.2.2.1‖ < T.fastRadius ∧
    ‖y.2.2.2.1‖ * roomOuterRightFactor_pub (additiveBRoomData S) < T.fastRadius ∧
    ‖y.2.2.2.2.1 - (S.stateCenter : ℂ)‖ < 7 / 4 * c' * P.ordinaryRadius ∧
    ‖y.2.2.2.2.2 - complexify S.parameterCenter‖ < 7 / 4 * c' * P.ordinaryRadius := by
  obtain ⟨_, _, _, _, _, _, hfast2⟩ := commonRadii_bounds P
  have hcc_room := hcc.trans (additiveBChargeCoreFraction_le_roomFraction _)
  have hc'_small : c' ≤ 1 / 4096 := hcc_room.trans (additiveBChargeRoomFraction_le_inv4096_pub _)
  have hc'_out : c' * roomOuterRightFactor_pub (additiveBRoomData S) ≤ 1 / 2048 := by
    obtain ⟨h1, h2, h3, h4⟩ := roomFactors_pos_pub (additiveBRoomData S)
    have hbr : 1 ≤ 1 + max 0 (additiveBRoomData S).boundRatio := by
      linarith [le_max_left (0 : ℝ) (additiveBRoomData S).boundRatio]
    have hden_pos : 0 < 2048 * (roomSlowPathFactor_pub (additiveBRoomData S) +
        roomSlowAnchorFactor_pub (additiveBRoomData S) +
        roomOuterRightFactor_pub (additiveBRoomData S) +
        roomFastPathFactor_pub (additiveBRoomData S)) *
        (1 + max 0 (additiveBRoomData S).boundRatio) := by nlinarith
    have hc_le : c' ≤ 1 / (2048 * (roomSlowPathFactor_pub (additiveBRoomData S) +
        roomSlowAnchorFactor_pub (additiveBRoomData S) +
        roomOuterRightFactor_pub (additiveBRoomData S) +
        roomFastPathFactor_pub (additiveBRoomData S)) *
        (1 + max 0 (additiveBRoomData S).boundRatio)) := by
      rw [additiveBChargeRoomFraction_eq_pub] at hcc_room
      exact hcc_room.trans (min_le_right _ _)
    rw [le_div_iff₀ hden_pos] at hc_le
    nlinarith
  rcases hy with ⟨hy_δ, hy_χ, hy_e, hy_d, hy_z, hy_η⟩
  set M4 := min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
    (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)
  have hM_tilt : M4 ≤ T.geometry.tilt := (min_le_left _ _).trans (min_le_right _ _)
  have hM_prof : M4 ≤ P.profileRadius :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hM_fast : M4 ≤ A.formal.fastRadius :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hM_ord : M4 ≤ P.ordinaryRadius / T.stateRadius * A.formal.fastRadius := min_le_right _ _
  have h74_nn : (0 : ℝ) ≤ 7 / 4 * c' := by positivity
  have hy_δ_tilt : ‖y.1‖ < T.geometry.tilt / 1000 := by
    have h1 : ‖y.1‖ < 7 / 4 * c' * T.geometry.tilt :=
      lt_of_lt_of_le (by simpa [M4, mul_assoc] using hy_δ) (mul_le_mul_of_nonneg_left hM_tilt h74_nn)
    have h2 : 7 / 4 * c' < 1 / 1000 := by linarith
    have h3 := mul_lt_mul_of_pos_right h2 T.geometry.tilt_positive
    linarith
  have hy_δ_sm : ‖y.1‖ < 1 / 1024 := by
    linarith [T.geometry.tilt_small, T.geometry.tilt_positive]
  have hy_χ_prof : ‖y.2.1‖ < 7 / 4 * c' * P.profileRadius :=
    lt_of_lt_of_le (by simpa [M4, mul_assoc] using hy_χ) (mul_le_mul_of_nonneg_left hM_prof h74_nn)
  have hy_e_ord : ‖y.2.2.1‖ < 7 / 4 * c' * (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) :=
    lt_of_lt_of_le (by simpa [M4, mul_assoc] using hy_e) (mul_le_mul_of_nonneg_left hM_ord h74_nn)
  have hy_e_fast : ‖y.2.2.1‖ < 7 / 4 * c' * A.formal.fastRadius :=
    lt_of_lt_of_le (by simpa [M4, mul_assoc] using hy_e) (mul_le_mul_of_nonneg_left hM_fast h74_nn)
  have hy_d_fast : ‖y.2.2.2.1‖ < 7 / 4 * c' * A.formal.fastRadius :=
    lt_of_lt_of_le (by simpa [M4, mul_assoc] using hy_d) (mul_le_mul_of_nonneg_left hM_fast h74_nn)
  have hAf_pos : 0 < A.formal.fastRadius := A.formal.fastRadius_positive
  have hfast8 : 7 / 4 * c' * A.formal.fastRadius < A.formal.fastRadius / 8 := by
    have h1 : 7 / 4 * c' ≤ 7 / 4 * (1 / 4096) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hAf_pos.le
    linarith
  have hfast_T : A.formal.fastRadius / 8 < T.fastRadius := by linarith
  have hd_out : ‖y.2.2.2.1‖ * roomOuterRightFactor_pub (additiveBRoomData S) < T.fastRadius := by
    have hfac_pos : 0 < roomOuterRightFactor_pub (additiveBRoomData S) := by
      linarith [(roomFactors_pos_pub (additiveBRoomData S)).2.2.1]
    calc ‖y.2.2.2.1‖ * roomOuterRightFactor_pub (additiveBRoomData S)
        ≤ (7 / 4 * c' * A.formal.fastRadius) * roomOuterRightFactor_pub (additiveBRoomData S) :=
          mul_le_mul_of_nonneg_right hy_d_fast.le hfac_pos.le
      _ = (7 / 4 * A.formal.fastRadius) * (c' * roomOuterRightFactor_pub (additiveBRoomData S)) := by
          ring
      _ ≤ (7 / 4 * A.formal.fastRadius) * (1 / 2048) :=
          mul_le_mul_of_nonneg_left hc'_out (by positivity)
      _ < T.fastRadius := by linarith
  exact ⟨hy_δ_sm, hy_δ_tilt, hy_χ_prof, hy_e_ord, hy_e_fast.trans hfast8,
    (hy_e_fast.trans hfast8).trans hfast_T, (hy_d_fast.trans hfast8).trans hfast_T,
    hd_out, by simpa [mul_assoc] using hy_z, by simpa [mul_assoc] using hy_η⟩

private lemma norm_exp_rat_mul_log_sub_le_pub {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    {B : ℝ} (hB1 : 1 ≤ B) (huv : ‖u‖ ≤ B * ‖v‖) (hvu : ‖v‖ ≤ B * ‖u‖) (q_rat : ℚ) :
    ‖Complex.exp (((q_rat : ℚ) : ℂ) * (Complex.log u - Complex.log v))‖ ≤
      B ^ (Nat.ceil |((q_rat : ℚ) : ℝ)|) := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let r : ℝ := ((q_rat : ℚ) : ℝ)
  have hre : (((q_rat : ℚ) : ℂ) * (Complex.log u - Complex.log v)).re =
      r * (Real.log ‖u‖ - Real.log ‖v‖) := by
    simp [r, Complex.mul_re, Complex.sub_re, Complex.log_re]
  have hlog1 : Real.log ‖u‖ - Real.log ‖v‖ ≤ Real.log B := by
    have h := Real.log_le_log hu_pos huv
    rw [Real.log_mul (by linarith) hv_pos.ne'] at h
    linarith
  have hlog2 : Real.log ‖v‖ - Real.log ‖u‖ ≤ Real.log B := by
    have h := Real.log_le_log hv_pos hvu
    rw [Real.log_mul (by linarith) hu_pos.ne'] at h
    linarith
  have habs : |Real.log ‖u‖ - Real.log ‖v‖| ≤ Real.log B := abs_le.mpr ⟨by linarith, hlog1⟩
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg hB1
  rw [Complex.norm_exp, hre]
  have hprod : r * (Real.log ‖u‖ - Real.log ‖v‖) ≤
      (Nat.ceil |r| : ℝ) * Real.log B := by
    calc r * (Real.log ‖u‖ - Real.log ‖v‖)
        ≤ |r * (Real.log ‖u‖ - Real.log ‖v‖)| := le_abs_self _
      _ = |r| * |Real.log ‖u‖ - Real.log ‖v‖| := abs_mul _ _
      _ ≤ |r| * Real.log B := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ ≤ (Nat.ceil |r| : ℝ) * Real.log B :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil |r|) hlogB_nn
  calc Real.exp (r * (Real.log ‖u‖ - Real.log ‖v‖))
      ≤ Real.exp ((Nat.ceil |r| : ℝ) * Real.log B) := Real.exp_le_exp.mpr hprod
    _ = (Real.exp (Real.log B)) ^ (Nat.ceil |r|) := by rw [← Real.exp_nat_mul]
    _ = B ^ (Nat.ceil |r|) := by rw [Real.exp_log (by linarith)]

private lemma ceil_fastPower_le_pub (S : AdditiveBSpec) :
    (∀ j : Fin S.left.count,
      Nat.ceil |((S.leftPower j : ℚ) : ℝ)| ≤ Nat.ceil (passageMargin (additiveBRoomData S))) ∧
    (∀ j : Fin S.right.count,
      Nat.ceil |((S.rightPower j : ℚ) : ℝ)| ≤ Nat.ceil (passageMargin (additiveBRoomData S))) := by
  refine ⟨fun j => Nat.ceil_mono ?_, fun j => Nat.ceil_mono ?_⟩
  · unfold passageMargin additiveBRoomData
    dsimp only
    have h1 : |((S.leftPower j : ℚ) : ℝ)| ≤ ∑ l, |((S.leftPower l : ℚ) : ℝ)| :=
      Finset.single_le_sum (f := fun l : Fin S.left.count => |((S.leftPower l : ℚ) : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ l, |((S.rightPower l : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · unfold passageMargin additiveBRoomData
    dsimp only
    have h1 : 0 ≤ ∑ l, |((S.leftPower l : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : |((S.rightPower j : ℚ) : ℝ)| ≤ ∑ l, |((S.rightPower l : ℚ) : ℝ)| :=
      Finset.single_le_sum (f := fun l : Fin S.right.count => |((S.rightPower l : ℚ) : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    linarith

private lemma dummyRadius_scaled_le_quarter {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) {Q P : ℂ}
    (hP : P ∈ Metric.ball (0 : ℂ) (2 * dummyRadius T K Q)) :
    (2 * (1 + ‖Q‖)) ^ (Nat.ceil (passageMargin (additiveBRoomData S))) * ‖P‖ ≤ 1 / 4 ∧
    ‖P‖ ≤ 1 := by
  have hP_lt : ‖P‖ < 2 * dummyRadius T K Q := by simpa [Metric.mem_ball] using hP
  have h1Q_pos : 0 < 1 + ‖Q‖ := by linarith [norm_nonneg Q]
  have h2_1Q_ge1 : 1 ≤ 2 * (1 + ‖Q‖) := by linarith [norm_nonneg Q]
  set E := Nat.ceil (passageMargin (additiveBRoomData S)) * (K + 1) + 1
  have hρ_le : dummyRadius T K Q ≤ (1 / 8) / (2 : ℝ) ^ E / (1 + ‖Q‖) ^ E := by
    change min (1 / 8) _ / (2 : ℝ) ^ E / (1 + ‖Q‖) ^ E ≤ _
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
      (by positivity)
  have hprod : (2 * (1 + ‖Q‖)) ^ E * ‖P‖ ≤ 1 / 4 := by
    have hpow2 : (2 : ℝ) ^ E ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpowQ : (1 + ‖Q‖) ^ E ≠ 0 := pow_ne_zero _ h1Q_pos.ne'
    calc (2 * (1 + ‖Q‖)) ^ E * ‖P‖
        ≤ (2 * (1 + ‖Q‖)) ^ E * (2 * ((1 / 8) / (2 : ℝ) ^ E / (1 + ‖Q‖) ^ E)) :=
          mul_le_mul_of_nonneg_left (hP_lt.le.trans (mul_le_mul_of_nonneg_left hρ_le (by norm_num)))
            (by positivity)
      _ = 1 / 4 := by
          rw [mul_pow]
          field_simp [hpow2, hpowQ]
          ring
  have hexp_le : Nat.ceil (passageMargin (additiveBRoomData S)) ≤ E := by
    dsimp [E]
    nlinarith
  have h1 : (2 * (1 + ‖Q‖)) ^ (Nat.ceil (passageMargin (additiveBRoomData S))) * ‖P‖ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h2_1Q_ge1 hexp_le) (norm_nonneg P)).trans hprod
  have hP_le : ‖P‖ ≤ (2 * (1 + ‖Q‖)) ^ (Nat.ceil (passageMargin (additiveBRoomData S))) * ‖P‖ := by
    have hp1 : 1 ≤ (2 * (1 + ‖Q‖)) ^ (Nat.ceil (passageMargin (additiveBRoomData S))) :=
      one_le_pow₀ h2_1Q_ge1
    nlinarith [norm_nonneg P]
  exact ⟨h1, (hP_le.trans h1).trans (by norm_num)⟩

/-- Public fast-profile norm bounds on `ball 0 (2 * dummyRadius T K Q)` for `innerRightProfilesB`,
`outerLeftProfilesB`, and `outerRightProfilesB`. -/
theorem dummyFastProfiles_bounds_pub {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ)
    {q Q p : ℂ} (hq3 : 3 < ‖q‖) (hqQ : 3 * ‖q‖ < ‖Q‖) (hp_near : ‖p - Q‖ ≤ ‖Q‖ / 64)
    {e : ComplexSpace S.left.count} {d : ComplexSpace S.right.count}
    (he : ‖e‖ < T.fastRadius) (hd : ‖d‖ < T.fastRadius)
    (hd_out : ‖d‖ * roomOuterRightFactor_pub (additiveBRoomData S) < T.fastRadius) :
    ‖outerRightProfilesB S Q p d‖ < T.fastRadius ∧
    ∀ P ∈ Metric.ball (0 : ℂ) (2 * dummyRadius T K Q),
      ‖innerRightProfilesB S q Q d P‖ < T.fastRadius ∧
      ‖outerLeftProfilesB S q p e P‖ < T.fastRadius := by
  obtain ⟨hceil_L, hceil_R⟩ := ceil_fastPower_le_pub S
  have hfast_pos : 0 < T.fastRadius := T.fastRadius_positive
  have hq_ne : q ≠ 0 := norm_pos_iff.mp (by linarith)
  have hQ_pos : 0 < ‖Q‖ := by linarith
  have hQ_ne : Q ≠ 0 := norm_pos_iff.mp hQ_pos
  have hp_lo : 63 / 64 * ‖Q‖ ≤ ‖p‖ := by
    have h := norm_sub_norm_le Q p
    rw [norm_sub_rev] at h
    linarith
  have hp_hi : ‖p‖ ≤ 65 / 64 * ‖Q‖ := by
    have h := norm_sub_norm_le p Q
    linarith
  have hp_pos : 0 < ‖p‖ := by linarith
  have hp_ne : p ≠ 0 := norm_pos_iff.mp hp_pos
  set B := 2 * (1 + ‖Q‖)
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [norm_nonneg Q]
  have hR_end : ‖outerRightProfilesB S Q p d‖ < T.fastRadius := by
    have hle : ‖outerRightProfilesB S Q p d‖ ≤
        ‖d‖ * roomOuterRightFactor_pub (additiveBRoomData S) := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg d)
        (by linarith [(roomFactors_pos_pub (additiveBRoomData S)).2.2.1]))).mpr fun j => ?_
      unfold outerRightProfilesB
      rw [norm_mul]
      let νj : ℝ := ((S.rightPower j : ℚ) : ℝ)
      have hexp_re : (((S.rightPower j : ℚ) : ℂ) * (Complex.log p - Complex.log Q)).re =
          νj * (Real.log ‖p‖ - Real.log ‖Q‖) := by
        simp [νj, Complex.mul_re, Complex.sub_re, Complex.log_re]
      have hlog1 : Real.log ‖p‖ - Real.log ‖Q‖ ≤ Real.log 2 := by
        have h := Real.log_le_log hp_pos (by linarith : ‖p‖ ≤ 2 * ‖Q‖)
        rw [Real.log_mul (by norm_num) hQ_pos.ne'] at h
        linarith
      have hlog2 : Real.log ‖Q‖ - Real.log ‖p‖ ≤ Real.log 2 := by
        have h := Real.log_le_log hQ_pos (by linarith : ‖Q‖ ≤ 2 * ‖p‖)
        rw [Real.log_mul (by norm_num) hp_pos.ne'] at h
        linarith
      have habs : |Real.log ‖p‖ - Real.log ‖Q‖| ≤ Real.log 2 := abs_le.mpr ⟨by linarith, hlog1⟩
      have hexp_le : ‖Complex.exp (((S.rightPower j : ℚ) : ℂ) * (Complex.log p - Complex.log Q))‖ ≤
          roomOuterRightFactor_pub (additiveBRoomData S) := by
        rw [Complex.norm_exp, hexp_re]
        have hprod : νj * (Real.log ‖p‖ - Real.log ‖Q‖) ≤ Real.log (Real.rpow 2 |νj|) := by
          change νj * (Real.log ‖p‖ - Real.log ‖Q‖) ≤ Real.log ((2 : ℝ) ^ |νj|)
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
            Real.log_exp, mul_comm (Real.log 2)]
          exact (le_abs_self _).trans ((abs_mul _ _).le.trans
            (mul_le_mul_of_nonneg_left habs (abs_nonneg _)))
        have h1 : Real.exp (νj * (Real.log ‖p‖ - Real.log ‖Q‖)) ≤ Real.rpow 2 |νj| :=
          (Real.exp_le_exp.mpr hprod).trans_eq (Real.exp_log (Real.rpow_pos_of_pos (by norm_num) _))
        have h2 : Real.rpow 2 |νj| ≤ roomOuterRightFactor_pub (additiveBRoomData S) := by
          unfold roomOuterRightFactor_pub additiveBRoomData
          dsimp only
          have hs : Real.rpow 2 |νj| ≤
              ∑ l : Fin S.right.count, Real.rpow 2 |((S.rightPower l : ℚ) : ℝ)| :=
            Finset.single_le_sum
              (f := fun l : Fin S.right.count => Real.rpow 2 |((S.rightPower l : ℚ) : ℝ)|)
              (fun _ _ => Real.rpow_nonneg (by norm_num) _) (Finset.mem_univ j)
          linarith
        exact h1.trans h2
      exact mul_le_mul (norm_le_pi_norm d j) hexp_le (norm_nonneg _) (norm_nonneg d)
    exact lt_of_le_of_lt hle hd_out
  refine ⟨hR_end, fun P hP => ?_⟩
  obtain ⟨hBW, hP1⟩ := dummyRadius_scaled_le_quarter T K hP
  have h_in : ‖innerRightProfilesB S q Q d P‖ ≤
      T.fastRadius * (B ^ (Nat.ceil (passageMargin (additiveBRoomData S))) * ‖P‖) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    unfold innerRightProfilesB
    rw [norm_mul, norm_mul, norm_pow]
    have hexp := (norm_exp_rat_mul_log_sub_le_pub hq_ne hQ_ne hB1
      (by dsimp [B]; nlinarith) (by dsimp [B]; nlinarith) (S.rightPower j)).trans
      (pow_le_pow_right₀ hB1 (hceil_R j))
    have hP_pow : ‖P‖ ^ S.right.weight j ≤ ‖P‖ := by
      simpa using pow_le_pow_of_le_one (norm_nonneg P) hP1 (S.right.positive j)
    calc ‖d j‖ * ‖Complex.exp (((S.rightPower j : ℚ) : ℂ) * (Complex.log q - Complex.log Q))‖ *
          ‖P‖ ^ S.right.weight j
        ≤ (T.fastRadius * B ^ (Nat.ceil (passageMargin (additiveBRoomData S)))) * ‖P‖ :=
          mul_le_mul
            (mul_le_mul ((norm_le_pi_norm d j).trans hd.le) hexp (norm_nonneg _) hfast_pos.le)
            hP_pow (by positivity) (by positivity)
      _ = T.fastRadius * (B ^ (Nat.ceil (passageMargin (additiveBRoomData S))) * ‖P‖) := by ring
  have h_out : ‖outerLeftProfilesB S q p e P‖ ≤
      T.fastRadius * (B ^ (Nat.ceil (passageMargin (additiveBRoomData S))) * ‖P‖) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    unfold outerLeftProfilesB
    rw [norm_mul, norm_mul, norm_pow]
    have hexp := (norm_exp_rat_mul_log_sub_le_pub hp_ne hq_ne hB1
      (by dsimp [B]; nlinarith) (by dsimp [B]; nlinarith) (S.leftPower j)).trans
      (pow_le_pow_right₀ hB1 (hceil_L j))
    have hP_pow : ‖P‖ ^ S.left.weight j ≤ ‖P‖ := by
      simpa using pow_le_pow_of_le_one (norm_nonneg P) hP1 (S.left.positive j)
    calc ‖e j‖ * ‖Complex.exp (((S.leftPower j : ℚ) : ℂ) * (Complex.log p - Complex.log q))‖ *
          ‖P‖ ^ S.left.weight j
        ≤ (T.fastRadius * B ^ (Nat.ceil (passageMargin (additiveBRoomData S)))) * ‖P‖ :=
          mul_le_mul
            (mul_le_mul ((norm_le_pi_norm e j).trans he.le) hexp (norm_nonneg _) hfast_pos.le)
            hP_pow (by positivity) (by positivity)
      _ = T.fastRadius * (B ^ (Nat.ceil (passageMargin (additiveBRoomData S))) * ‖P‖) := by ring
  have hquarter : T.fastRadius * (B ^ (Nat.ceil (passageMargin (additiveBRoomData S))) * ‖P‖) <
      T.fastRadius := by
    have := mul_le_mul_of_nonneg_left hBW hfast_pos.le
    linarith
  exact ⟨lt_of_le_of_lt h_in hquarter, lt_of_le_of_lt h_out hquarter⟩

theorem innerRightProfilesB_ball_lt {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool) (K : ℕ)
    {q Q : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc)
      (additiveBChargeAngle0 Pc) upper)
    {y : AdditiveBBoundedPoint S}
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))) :
    ∀ P_dum ∈ Metric.ball (0 : ℂ) (2 * dummyRadius T K Q),
      ‖innerRightProfilesB S q Q y.2.2.2.1 P_dum‖ < T.fastRadius := by
  have hθ3 : 3 ≤ additiveBChargeTheta0 Pc := le_max_left 3 Pc.threshold
  have hq3 : 3 < ‖q‖ := lt_of_le_of_lt hθ3 (hqQ.1.trans_le (Complex.re_le_norm q))
  obtain ⟨_, _, _, _, _, he, hd, hd_out, _, _⟩ := boundedPoint_radii_bounds P hc' hcc hy
  have hnearQ : ‖Q - Q‖ ≤ ‖Q‖ / 64 := by
    rw [sub_self, norm_zero]
    positivity
  exact fun P_dum hP =>
    ((dummyFastProfiles_bounds_pub T K hq3 hqQ.2.1 hnearQ he hd hd_out).2 P_dum hP).1

/-! ### 2. Shrinking state radius of `SlowChargeInnerParam` and Schwarz-type bound -/

/-- Shrink the state radius of a `SlowChargeInnerParam` record to `ρ' ∈ (0, G.radius]`. -/
def SlowChargeInnerParam.restrictRadius {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) (ρ' : ℝ)
    (hpos : 0 < ρ') (hle : ρ' ≤ G.radius) :
    SlowChargeInnerParam d r θ₀ α₀ room upper where
  center := G.center
  radius := ρ'
  radius_pos := hpos
  inner := G.inner
  innerFormal := G.innerFormal
  formalRadius := G.formalRadius
  formalRadius_gt := G.formalRadius_gt
  gevrey := G.gevrey
  one_le_gevrey := G.one_le_gevrey
  inner_analytic := fun R => (G.inner_analytic R).mono fun p hp =>
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
      Metric.ball_subset_ball hle hp.2.2.2.2.2⟩
  inner_bound := fun R q z w u hv hw hu =>
    G.inner_bound R q z w u hv hw (Metric.ball_subset_ball hle hu)
  inner_anchor := by
    obtain ⟨c, A', P', hc, hA', hP', hanc⟩ := G.inner_anchor
    exact ⟨c, A', P', hc, hA', hP', fun R R' q z w u h1 hRR' hR'2 hq hqR hz hw hcap hu =>
      hanc R R' q z w u h1 hRR' hR'2 hq hqR hz hw hcap (Metric.ball_subset_ball hle hu)⟩
  innerFormal_analytic := fun k => (G.innerFormal_analytic k).mono
    (Set.prod_mono Subset.rfl (Set.prod_mono Subset.rfl (Metric.ball_subset_ball hle)))
  innerFormal_bound := fun k z w u hz hw hu =>
    G.innerFormal_bound k z w u hz hw (Metric.ball_subset_ball hle hu)
  inner_formal := by
    obtain ⟨p₀, hp₀, hrem⟩ := G.inner_formal
    refine ⟨p₀, hp₀, fun prop hprop hle_p => ?_⟩
    obtain ⟨dc, cc, hdc, hcc', hb⟩ := hrem prop hprop hle_p
    exact ⟨dc, cc, hdc, hcc', fun R q z w u hv hw hu J hJ1 hJ2 =>
      hb R q z w u hv hw (Metric.ball_subset_ball hle hu) J hJ1 hJ2⟩

theorem SlowChargeInnerParam.link_restrictRadius {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) (ρ' : ℝ)
    (hpos : 0 < ρ') (hle : ρ' ≤ G.radius)
    {g : ℝ → ℂ → ℂ → ComplexSpace a → ℂ → ℂ} (hG : SlowChargeInnerParamLink s₀ G g) :
    SlowChargeInnerParamLink s₀ (G.restrictRadius ρ' hpos hle) g := by
  obtain ⟨T₀, dc, cc, hdc, hcc', hlink⟩ := hG
  exact ⟨T₀, dc, cc, hdc, hcc', fun q Q hqQ hT w hw R hR1 hR2 hqR u hu =>
    hlink q Q hqQ hT w hw R hR1 hR2 hqR u (Metric.ball_subset_ball hle hu)⟩

/-- Schwarz-type Lipschitz bound at `0` on a finite-dimensional norm ball: if `g` is holomorphic
and bounded by `M` on `ball 0 ρ` with `g 0 = 0`, then `‖g e‖ ≤ (2 * M / ρ) * ‖e‖` for `‖e‖ ≤ ρ / 4`. -/
theorem holo_zero_lip {n : ℕ} {g : ComplexSpace n → ℂ} {ρ M : ℝ}
    (hρ : 0 < ρ) (_hM_nn : 0 ≤ M)
    (han : AnalyticOnNhd ℂ g (Metric.ball (0 : ComplexSpace n) ρ))
    (h0 : g 0 = 0)
    (hbd : ∀ x ∈ Metric.ball (0 : ComplexSpace n) ρ, ‖g x‖ ≤ M)
    {e : ComplexSpace n} (he : ‖e‖ ≤ ρ / 4) :
    ‖g e‖ ≤ 2 * M / ρ * ‖e‖ := by
  by_cases he0 : e = 0
  · subst he0
    simp [h0]
  · have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he0
    let Lz : ℂ → ComplexSpace n := fun z => (z / (‖e‖ : ℂ)) • e
    let φ : ℂ → ℂ := fun t => g (Lz t)
    have hmap : ∀ {t : ℂ}, ‖t‖ < ρ → Lz t ∈ Metric.ball (0 : ComplexSpace n) ρ := by
      intro t ht
      dsimp [Lz]
      rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos he_pos, div_mul_cancel₀ _ he_pos.ne']
      exact ht
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) ρ) := by
      intro t ht
      have hlin : AnalyticAt ℂ Lz t := by
        have hc : Lz = fun z : ℂ => z • (((‖e‖ : ℂ)⁻¹) • e) := by
          ext z i
          simp [Lz, div_eq_mul_inv, mul_assoc]
        rw [hc]
        exact analyticAt_id.smul analyticAt_const
      exact ((han (Lz t) (hmap (by simpa [Metric.mem_ball] using ht))).comp
        hlin).differentiableAt.differentiableWithinAt
    have hcl_sub : Metric.closedBall (0 : ℂ) (ρ / 4) ⊆ Metric.ball (0 : ℂ) ρ :=
      Metric.closedBall_subset_ball (by linarith)
    have hφ_diff_cl : ∀ x ∈ Metric.closedBall (0 : ℂ) (ρ / 4), DifferentiableAt ℂ φ x :=
      fun x hx => (hφ_diff x (hcl_sub hx)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hcl_sub hx))
    have hφ_deriv : ∀ x ∈ Metric.closedBall (0 : ℂ) (ρ / 4), ‖deriv φ x‖ ≤ 2 * M / ρ := by
      intro x hx
      have hr2 : 0 < ρ / 2 := by linarith
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hcl_x : Metric.closedBall x (ρ / 2) ⊆ Metric.ball (0 : ℂ) ρ := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖z‖ = ‖(z - x) + x‖ := by congr 1; abel
          _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
          _ ≤ ρ / 2 + ρ / 4 := add_le_add hz hx
          _ < ρ := by linarith
      have hcl_ball : closure (Metric.ball x (ρ / 2)) ⊆ Metric.ball (0 : ℂ) ρ :=
        Metric.closure_ball_subset_closedBall.trans hcl_x
      have hsph : ∀ z ∈ Metric.sphere x (ρ / 2), ‖φ z‖ ≤ M := by
        intro z hz
        have hz_ball := hcl_x (Metric.sphere_subset_closedBall hz)
        exact hbd _ (hmap (by simpa [Metric.mem_ball] using hz_ball))
      have hcau := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr2
        ((hφ_diff.mono hcl_ball).diffContOnCl) hsph
      calc ‖deriv φ x‖ ≤ M / (ρ / 2) := hcau
        _ = 2 * M / ρ := by field_simp
    have hmem_e : (‖e‖ : ℂ) ∈ Metric.closedBall (0 : ℂ) (ρ / 4) := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos he_pos]
      exact he
    have hmem_0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (ρ / 4) :=
      Metric.mem_closedBall_self (by positivity)
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le hφ_diff_cl hφ_deriv
      (convex_closedBall (0 : ℂ) (ρ / 4)) hmem_0 hmem_e
    have hφe : φ (‖e‖ : ℂ) = g e := by
      have hne_c : (‖e‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he_pos.ne'
      simp [φ, Lz, div_self hne_c]
    have hφ0 : φ 0 = 0 := by simp [φ, Lz, h0]
    rw [hφe, hφ0, sub_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he_pos] at hmv
    exact hmv

/-! ### 3. Tightened pure-left inverse `exists_pureLeftFactor_ordinary` -/

theorem residualModuli_admissible {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} {P : AdditiveBCommonPrimitives A} {c' θ : ℝ}
    (Pc : AdditiveBComplexPassage P c' θ) {upper : Bool} {R : ℝ} {q : ℂ}
    (hq : q ∈ additiveInnerRoom (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc) upper)
    (hqR : ‖q‖ < 2 * R) :
    ResidualInnerAdmissible T q (residualInnerModulus T (additiveBChargeTheta0 Pc) q R)
      (residualOuterModulus (additiveBChargeTheta0 Pc) R) ∧
    (residualOuterModulus (additiveBChargeTheta0 Pc) R ≤ 2 * R ∨
      residualOuterModulus (additiveBChargeTheta0 Pc) R ≤ 4 * ‖q‖) := by
  set θ₀ := additiveBChargeTheta0 Pc
  set R₀ := residualOuterModulus θ₀ R
  set q₀ := residualInnerModulus T θ₀ q R
  have hθG : T.geometry.threshold < θ₀ :=
    lt_of_le_of_lt (le_max_right 1 T.geometry.threshold)
      (lt_of_lt_of_le Pc.threshold_large (threshold_le_additiveBChargeTheta0 Pc))
  have hq_gt : θ₀ < ‖q‖ := hq.1.trans_le (Complex.re_le_norm q)
  have hR0_ge_2R : 2 * R ≤ R₀ := le_max_left _ _
  have hR0_ge_4θ : 4 * θ₀ ≤ R₀ := le_max_right _ _
  have hq0_def : q₀ = (max T.geometry.threshold (‖q‖ / 4) + min ‖q‖ (R₀ / 4)) / 2 := rfl
  have hadm : ResidualInnerAdmissible T q q₀ R₀ := by
    have hθ_pos : 0 < θ₀ := lt_of_lt_of_le zero_lt_three (le_max_left 3 Pc.threshold)
    have hmin_th : T.geometry.threshold < min ‖q‖ (R₀ / 4) :=
      lt_min (lt_trans hθG hq_gt) (by linarith)
    have hmin_q4 : ‖q‖ / 4 < min ‖q‖ (R₀ / 4) :=
      lt_min (by linarith) (by linarith)
    have hmax_q : max T.geometry.threshold (‖q‖ / 4) < ‖q‖ :=
      max_lt (lt_trans hθG hq_gt) (by linarith)
    have hmax_R4 : max T.geometry.threshold (‖q‖ / 4) < R₀ / 4 :=
      max_lt (by linarith) (by linarith)
    have hmax_l := le_max_left T.geometry.threshold (‖q‖ / 4)
    have hmax_r := le_max_right T.geometry.threshold (‖q‖ / 4)
    have hmin_l := min_le_left ‖q‖ (R₀ / 4)
    have hmin_r := min_le_right ‖q‖ (R₀ / 4)
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · linarith
  have hor : R₀ ≤ 2 * R ∨ R₀ ≤ 4 * ‖q‖ := by
    by_cases hcmp : 4 * θ₀ ≤ 2 * R
    · left
      exact max_le le_rfl hcmp
    · right
      exact max_le (by linarith) (by linarith)
  exact ⟨hadm, hor⟩

theorem rightTail_true_zero_at_zero {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (upper : Bool) {q₀ R₀ : ℝ} {x : AdditiveBPoint S}
    (hq_th : T.geometry.threshold < q₀) (h4qR : 4 * q₀ < R₀)
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
      upper q₀ R₀) :
    T.rightTail true 0 upper q₀ R₀ x 0 = 0 := by
  have h0_fast : ‖(0 : ComplexSpace S.left.count)‖ < T.fastRadius := by
    simpa using T.fastRadius_positive
  have hsum := T.right_tail_sum true 0 upper q₀ R₀ x 0 hq_th h4qR hx h0_fast
  have hterm0 : ∀ m : Fin S.left.count → ℕ,
      (if true then T.transformCoefficient upper q₀ R₀ (Fin.append m 0) x else
        T.driftCoefficient upper q₀ R₀ (Fin.append m 0) x) * fastMonomial 0 m = 0 := by
    intro m
    by_cases hm : m = 0
    · subst hm
      have himb : additiveImbalance S (Fin.append (0 : Fin S.left.count → ℕ) 0) = 0 := by
        simp [additiveImbalance, additiveLeftCharge, additiveRightCharge]
      simp [T.transform_balanced upper q₀ R₀ _ x himb]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
      have hmon : fastMonomial (0 : ComplexSpace S.left.count) m = 0 := by
        unfold fastMonomial
        exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
      rw [hmon, mul_zero]
  have hfun0 := funext hterm0
  rw [hfun0] at hsum
  exact hsum.unique hasSum_zero

theorem residualPositivePower_le_roomBound (S : AdditiveBSpec) (j : Fin S.slow.count)
    (hpos : 0 ≤ S.slow.exponent j) :
    ((residualPositivePower S j : ℕ) : ℝ) =
      ((S.slow.exponent j : ℚ) : ℝ) * (additiveBDenominator S : ℝ) ∧
    residualPositivePower S j ≤
      additiveBDenominator S * (1 + additiveBRoomExponentBound (additiveBRoomData S)) := by
  set d := additiveBDenominator S
  set ej := S.slow.exponent j
  have hd_pos : 0 < d := additiveBDenominator_pos S
  have hdvd : ej.den ∣ d := additiveBDenominator_dvd_slow S j
  have hdiv : ((ratDenomNum ej d : ℤ) : ℚ) = ej * (d : ℚ) := by
    have h1 : (((ratDenomNum ej d : ℤ) : ℚ) : ℂ) / ((d : ℚ) : ℂ) = ((ej : ℚ) : ℂ) := by
      simpa using ratDenomNum_div_eq hd_pos hdvd
    have h2 : ((ratDenomNum ej d : ℤ) : ℚ) / (d : ℚ) = ej := by exact_mod_cast h1
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    exact (div_eq_iff hd_ne).mp h2
  have hnum_eq : (ej * (d : ℚ)).num = ratDenomNum ej d := by
    rw [← hdiv, Rat.num_intCast]
  have hnum_nn : 0 ≤ (ej * (d : ℚ)).num :=
    Rat.num_nonneg.mpr (mul_nonneg hpos (Nat.cast_nonneg d))
  have hcast_eq : ((residualPositivePower S j : ℕ) : ℝ) = ((ej : ℚ) : ℝ) * (d : ℝ) := by
    unfold residualPositivePower
    have htonat : (((ej * (d : ℚ)).num.toNat : ℕ) : ℤ) = ratDenomNum ej d :=
      (Int.toNat_of_nonneg hnum_nn).trans hnum_eq
    have h1 : (((ej * (d : ℚ)).num.toNat : ℕ) : ℚ) = ((ratDenomNum ej d : ℤ) : ℚ) := by
      exact_mod_cast htonat
    have h2 : (((ej * (d : ℚ)).num.toNat : ℕ) : ℚ) = ej * (d : ℚ) := h1.trans hdiv
    have h3 : (((ej * (d : ℚ)).num.toNat : ℕ) : ℝ) = ((ej * (d : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast h2
    simpa [Rat.cast_mul, Rat.cast_natCast] using h3
  refine ⟨hcast_eq, ?_⟩
  have hceil_le : Nat.ceil |((ej : ℚ) : ℝ)| ≤ additiveBRoomExponentBound (additiveBRoomData S) := by
    unfold additiveBRoomExponentBound additiveBRoomData
    dsimp only
    have hs : Nat.ceil |((ej : ℚ) : ℝ)| ≤
        ∑ l : Fin S.slow.count, Nat.ceil |((S.slow.exponent l : ℚ) : ℝ)| :=
      Finset.single_le_sum
        (f := fun l : Fin S.slow.count => Nat.ceil |((S.slow.exponent l : ℚ) : ℝ)|)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hej_le : ((ej : ℚ) : ℝ) ≤ (1 + additiveBRoomExponentBound (additiveBRoomData S) : ℝ) := by
    calc ((ej : ℚ) : ℝ) ≤ |((ej : ℚ) : ℝ)| := le_abs_self _
      _ ≤ (Nat.ceil |((ej : ℚ) : ℝ)| : ℝ) := Nat.le_ceil _
      _ ≤ (additiveBRoomExponentBound (additiveBRoomData S) : ℝ) := by exact_mod_cast hceil_le
      _ ≤ 1 + (additiveBRoomExponentBound (additiveBRoomData S) : ℝ) := by linarith
  have hreal_le : ((residualPositivePower S j : ℕ) : ℝ) ≤
      ((d * (1 + additiveBRoomExponentBound (additiveBRoomData S)) : ℕ) : ℝ) := by
    rw [hcast_eq]
    calc ((ej : ℚ) : ℝ) * (d : ℝ)
        ≤ (1 + (additiveBRoomExponentBound (additiveBRoomData S) : ℝ)) * (d : ℝ) :=
          mul_le_mul_of_nonneg_right hej_le (Nat.cast_nonneg d)
      _ = ((d * (1 + additiveBRoomExponentBound (additiveBRoomData S)) : ℕ) : ℝ) := by
          push_cast; ring
  exact_mod_cast hreal_le

private lemma residualInnerSlowArguments_profile_lt
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    {z : ℂ} (hz : ‖z‖ < 8 * additiveBChargeRadius (additiveBDenominator S))
    {w : ComplexSpace a}
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (u : ℂ) {m : ℝ} (hm_pos : 0 < m) :
    ‖fun i : Fin (S.slow.count + 1) =>
      residualInnerSlowArguments S (m : ℂ) z (additiveBComplexBounded C w) u
        (Fin.castAdd (1 + S.ordinaryDimension) i) *
        (if 0 < additiveSlowWeight S.slow i then
          (Real.rpow (4 * m) (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ <
      A.formal.profileRadius := by
  let d := additiveBDenominator S
  let r := additiveBChargeRadius d
  let y := additiveBComplexBounded C w
  obtain ⟨_, _, hp_form, _, _, _, _⟩ := commonRadii_bounds P
  have hc'_small : c' ≤ 1 / 4096 := hcc.trans (additiveBChargeCoreFraction_le_inv4096 _)
  have hPprof_pos : 0 < P.profileRadius := P.profileRadius_positive
  have hm_norm : ‖(m : ℂ)‖ = m := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm_pos]
  obtain ⟨_, _, hy_χ, _, _, _, _, _, _, _⟩ := boundedPoint_radii_bounds P hc' hcc hw
  have h8r_ge1 : 1 ≤ 8 * r := by linarith [additiveBChargeRadius_ge_sixteen d]
  have hcc_prod : c' * (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) ≤
      additiveBChargeRoomFraction (additiveBRoomData S) := by
    have hden_pos : 0 < (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) :=
      pow_pos (by linarith) _
    have hcc' : c' ≤ additiveBChargeRoomFraction (additiveBRoomData S) /
        (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) := hcc
    rwa [le_div_iff₀ hden_pos] at hcc'
  obtain ⟨hf1, hf2, hf3, hf4⟩ := roomFactors_pos_pub (additiveBRoomData S)
  have hfac_pos : 0 < roomSlowAnchorFactor_pub (additiveBRoomData S) :=
    lt_of_lt_of_le zero_lt_one hf2
  have hc'_anc : c' * (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) *
      roomSlowAnchorFactor_pub (additiveBRoomData S) ≤ 1 / 2048 := by
    have hbr : 1 ≤ 1 + max 0 (additiveBRoomData S).boundRatio := by
      linarith [le_max_left (0 : ℝ) (additiveBRoomData S).boundRatio]
    have hsum_pos : 0 < roomSlowPathFactor_pub (additiveBRoomData S) +
        roomSlowAnchorFactor_pub (additiveBRoomData S) +
        roomOuterRightFactor_pub (additiveBRoomData S) +
        roomFastPathFactor_pub (additiveBRoomData S) := by linarith
    have hden_pos : 0 < 2048 * (roomSlowPathFactor_pub (additiveBRoomData S) +
        roomSlowAnchorFactor_pub (additiveBRoomData S) +
        roomOuterRightFactor_pub (additiveBRoomData S) +
        roomFastPathFactor_pub (additiveBRoomData S)) *
        (1 + max 0 (additiveBRoomData S).boundRatio) :=
      mul_pos (mul_pos (by norm_num) hsum_pos) (by linarith)
    have hfrac_le : additiveBChargeRoomFraction (additiveBRoomData S) ≤
        1 / (2048 * (roomSlowPathFactor_pub (additiveBRoomData S) +
          roomSlowAnchorFactor_pub (additiveBRoomData S) +
          roomOuterRightFactor_pub (additiveBRoomData S) +
          roomFastPathFactor_pub (additiveBRoomData S)) *
          (1 + max 0 (additiveBRoomData S).boundRatio)) := by
      rw [additiveBChargeRoomFraction_eq_pub]
      exact min_le_right _ _
    have hle := hcc_prod.trans hfrac_le
    rw [le_div_iff₀ hden_pos] at hle
    have hfac_le_den : 2048 * roomSlowAnchorFactor_pub (additiveBRoomData S) ≤
        2048 * (roomSlowPathFactor_pub (additiveBRoomData S) +
          roomSlowAnchorFactor_pub (additiveBRoomData S) +
          roomOuterRightFactor_pub (additiveBRoomData S) +
          roomFastPathFactor_pub (additiveBRoomData S)) *
          (1 + max 0 (additiveBRoomData S).boundRatio) := by
      calc 2048 * roomSlowAnchorFactor_pub (additiveBRoomData S)
          = (2048 * roomSlowAnchorFactor_pub (additiveBRoomData S)) * 1 := (mul_one _).symm
        _ ≤ (2048 * (roomSlowPathFactor_pub (additiveBRoomData S) +
              roomSlowAnchorFactor_pub (additiveBRoomData S) +
              roomOuterRightFactor_pub (additiveBRoomData S) +
              roomFastPathFactor_pub (additiveBRoomData S))) *
              (1 + max 0 (additiveBRoomData S).boundRatio) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hbr
              zero_le_one (by positivity)
    have hprod_nn : 0 ≤ c' *
        (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) :=
      mul_nonneg hc'.le (pow_nonneg (by linarith) _)
    have hmul_le := (mul_le_mul_of_nonneg_left hfac_le_den hprod_nn).trans hle
    linarith [show c' * (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) *
      (2048 * roomSlowAnchorFactor_pub (additiveBRoomData S)) =
      2048 * (c' * (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) *
        roomSlowAnchorFactor_pub (additiveBRoomData S)) by ring]
  rw [pi_norm_lt_iff A.formal.profileRadius_positive]
  intro i
  have hslot : residualInnerSlowArguments S (m : ℂ) z y u
      (Fin.castAdd (1 + S.ordinaryDimension) i) =
      residualInnerAmplitudes S (m : ℂ) z y (Fin.castAdd S.ordinaryDimension i) := by
    simp [residualInnerSlowArguments, Fin.append_left]
  rw [hslot]
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · have hw_eq : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
      simp [additiveSlowWeight, Fin.append_left]
    have hamp_j : residualInnerAmplitudes S (m : ℂ) z y
        (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) =
        y.2.1 j * (if S.slow.exponent j < 0 then
          Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2)
        else z ^ residualPositivePower S j *
          Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log (m : ℂ))) := by
      simp [residualInnerAmplitudes, Fin.append_left]
    rw [hamp_j, hw_eq]
    have hj_norm : ‖y.2.1 j‖ ≤ 7 / 4 * c' * P.profileRadius :=
      (norm_le_pi_norm y.2.1 j).trans hy_χ.le
    let rj : ℝ := ((S.slow.exponent j : ℚ) : ℝ)
    have hfac_j : ∀ b : ℝ, 1 ≤ b → b ≤ 128 →
        Real.rpow b |rj| ≤ roomSlowAnchorFactor_pub (additiveBRoomData S) := by
      intro b hb1 hb128
      have hb_le : Real.rpow b |rj| ≤ Real.rpow 128 |rj| :=
        Real.rpow_le_rpow (by linarith) hb128 (abs_nonneg rj)
      unfold roomSlowAnchorFactor_pub additiveBRoomData
      dsimp only
      have hs : Real.rpow 128 |rj| ≤
          ∑ l : Fin S.slow.count, Real.rpow 128 |((S.slow.exponent l : ℚ) : ℝ)| :=
        Finset.single_le_sum
          (f := fun l : Fin S.slow.count => Real.rpow 128 |((S.slow.exponent l : ℚ) : ℝ)|)
          (fun _ _ => Real.rpow_nonneg (by norm_num) _) (Finset.mem_univ j)
      linarith
    by_cases hlt0 : S.slow.exponent j < 0
    · have hn0 : ¬ (0 < S.slow.exponent j) := not_lt_of_gt hlt0
      simp only [hlt0, hn0, ↓reduceIte, mul_one]
      rw [norm_mul, Complex.norm_exp]
      have hlog2 : (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2).re =
          |rj| * Real.log 2 := by
        have hrj_neg : rj < 0 := Rat.cast_lt_zero.mpr hlt0
        have hlog2_re : (Complex.log 2).re = Real.log 2 := by
          rw [Complex.log_re]; norm_num
        simp [rj, Complex.mul_re, hlog2_re, abs_of_neg hrj_neg]
      rw [hlog2]
      have hexp2 : Real.exp (|rj| * Real.log 2) = Real.rpow 2 |rj| := by
        change Real.exp (|rj| * Real.log 2) = (2 : ℝ) ^ |rj|
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      rw [hexp2]
      have hpow1 : 1 ≤ (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) :=
        one_le_pow₀ h8r_ge1
      have hc'_anc1 : c' * roomSlowAnchorFactor_pub (additiveBRoomData S) ≤ 1 / 2048 := by
        calc c' * roomSlowAnchorFactor_pub (additiveBRoomData S)
            = c' * 1 * roomSlowAnchorFactor_pub (additiveBRoomData S) := by ring
          _ ≤ c' * (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) *
                roomSlowAnchorFactor_pub (additiveBRoomData S) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 hc'.le) hfac_pos.le
          _ ≤ 1 / 2048 := hc'_anc
      calc ‖y.2.1 j‖ * Real.rpow 2 |rj|
          ≤ (7 / 4 * c' * P.profileRadius) * roomSlowAnchorFactor_pub (additiveBRoomData S) :=
            mul_le_mul hj_norm (hfac_j 2 (by norm_num) (by norm_num))
              (Real.rpow_nonneg (by norm_num) _) (by positivity)
        _ = (7 / 4 * P.profileRadius) * (c' * roomSlowAnchorFactor_pub (additiveBRoomData S)) := by
            ring
        _ ≤ (7 / 4 * P.profileRadius) * (1 / 2048) :=
            mul_le_mul_of_nonneg_left hc'_anc1 (by positivity)
        _ < A.formal.profileRadius := by linarith
    · have hge0 : 0 ≤ S.slow.exponent j := not_lt.mp hlt0
      obtain ⟨_, hp_le⟩ := residualPositivePower_le_roomBound S j hge0
      have hz_pow : ‖z ^ residualPositivePower S j‖ ≤
          (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) := by
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg z) hz.le _).trans
          (pow_le_pow_right₀ h8r_ge1 hp_le)
      by_cases hgt0 : 0 < S.slow.exponent j
      · simp only [hlt0, hgt0, ↓reduceIte]
        have hrj_pos : 0 < rj := Rat.cast_pos.mpr hgt0
        have hexp_m : ‖Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log (m : ℂ))‖ *
            ‖(Real.rpow (4 * m) rj : ℂ)‖ = Real.rpow 4 |rj| := by
          have hexp1 : ‖Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log (m : ℂ))‖ =
              Real.exp (-rj * Real.log m) := by
            rw [Complex.norm_exp]
            congr 1
            have hlog_re : (Complex.log (m : ℂ)).re = Real.log m := by
              rw [Complex.log_re, hm_norm]
            simp [rj, Complex.mul_re, hlog_re]
          have hexp2 : ‖(Real.rpow (4 * m) rj : ℂ)‖ = Real.exp (Real.log (4 * m) * rj) := by
            change ‖(((4 * m : ℝ) ^ rj : ℝ) : ℂ)‖ = _
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.rpow_nonneg (by positivity) rj),
              Real.rpow_def_of_pos (by positivity) rj]
          rw [hexp1, hexp2, ← Real.exp_add, abs_of_pos hrj_pos]
          change Real.exp (-rj * Real.log m + Real.log (4 * m) * rj) = (4 : ℝ) ^ rj
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4) rj]
          congr 1
          rw [Real.log_mul (by norm_num) hm_pos.ne']
          ring
        have hnorm_split :
            ‖y.2.1 j * (z ^ residualPositivePower S j *
                Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log (m : ℂ))) *
              (Real.rpow (4 * m) rj : ℂ)‖ =
            ‖y.2.1 j‖ * ‖z ^ residualPositivePower S j‖ * Real.rpow 4 |rj| := by
          calc ‖y.2.1 j * (z ^ residualPositivePower S j *
                  Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log (m : ℂ))) *
                (Real.rpow (4 * m) rj : ℂ)‖
              = ‖y.2.1 j‖ * ‖z ^ residualPositivePower S j‖ *
                  (‖Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log (m : ℂ))‖ *
                    ‖(Real.rpow (4 * m) rj : ℂ)‖) := by
                rw [norm_mul, norm_mul, norm_mul]; ring
            _ = ‖y.2.1 j‖ * ‖z ^ residualPositivePower S j‖ * Real.rpow 4 |rj| := by
                rw [hexp_m]
        change ‖y.2.1 j * (z ^ residualPositivePower S j *
            Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log (m : ℂ))) *
          (Real.rpow (4 * m) rj : ℂ)‖ < A.formal.profileRadius
        rw [hnorm_split]
        calc ‖y.2.1 j‖ * ‖z ^ residualPositivePower S j‖ * Real.rpow 4 |rj|
            ≤ (7 / 4 * c' * P.profileRadius) *
                (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) *
                roomSlowAnchorFactor_pub (additiveBRoomData S) :=
              mul_le_mul (mul_le_mul hj_norm hz_pow (norm_nonneg _) (by positivity))
                (hfac_j 4 (by norm_num) (by norm_num))
                (Real.rpow_nonneg (by norm_num) _) (by positivity)
          _ = (7 / 4 * P.profileRadius) *
                (c' * (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) *
                  roomSlowAnchorFactor_pub (additiveBRoomData S)) := by ring
          _ ≤ (7 / 4 * P.profileRadius) * (1 / 2048) :=
              mul_le_mul_of_nonneg_left hc'_anc (by positivity)
          _ < A.formal.profileRadius := by linarith
      · have heq0 : S.slow.exponent j = 0 := le_antisymm (not_lt.mp hgt0) hge0
        have hp0 : residualPositivePower S j = 0 := by
          unfold residualPositivePower; simp [heq0]
        rw [heq0, hp0]
        simp only [lt_irrefl, ↓reduceIte, pow_zero, Rat.cast_zero, neg_zero,
          zero_mul, Complex.exp_zero, mul_one]
        have : 7 / 4 * c' * P.profileRadius ≤ 7 / 4 * (1 / 4096) * P.profileRadius :=
          mul_le_mul_of_nonneg_right (by linarith) hPprof_pos.le
        exact hj_norm.trans_lt (by linarith)
  · have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    have hw_eq : additiveSlowWeight S.slow (Fin.natAdd S.slow.count 0) = -1 := by
      simp [additiveSlowWeight, Fin.append_right]
    have hn0 : ¬ (0 : ℚ) < -1 := by norm_num
    have hamp_k : residualInnerAmplitudes S (m : ℂ) z y
        (Fin.castAdd S.ordinaryDimension (Fin.natAdd S.slow.count 0)) = 2 * y.1 := by
      simp [residualInnerAmplitudes, Fin.append_left, Fin.append_right]
    rw [hamp_k, hw_eq]
    simp only [hn0, ↓reduceIte, mul_one, norm_mul, Complex.norm_ofNat]
    have hy_δ_prof : ‖y.1‖ < 7 / 4 * c' * P.profileRadius := by
      rcases hw with ⟨hy_δ, _, _, _, _, _⟩
      have hm_p : min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) ≤ P.profileRadius :=
        ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
      exact lt_of_lt_of_le (by simpa [y, mul_assoc] using hy_δ)
        (mul_le_mul_of_nonneg_left hm_p (by positivity))
    have : 2 * (7 / 4 * c' * P.profileRadius) ≤ 2 * (7 / 4 * (1 / 4096) * P.profileRadius) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) hPprof_pos.le) (by norm_num)
    linarith

/-- Radial-limit transfer of `T.pure_left_small` to `A.formal.formalTail true (.right 0) 0 0`. -/
private lemma formalTail_true_right_zero_norm_le
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S) (upper : Bool)
    {z : ℂ} (hz : ‖z‖ < 8 * additiveBChargeRadius (additiveBDenominator S))
    {w : ComplexSpace a}
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    {u : ℂ} (hu_ord : ‖u - (S.stateCenter : ℂ)‖ < P.ordinaryRadius / 2)
    (hX_box : residualInnerFormalArguments S z (additiveBComplexBounded C w) u ∈
      additiveBFormalBox S (4 * A.formal.profileRadius) (4 * A.formal.ordinaryRadius))
    {E : ComplexSpace S.left.count} (hE_lt : ‖E‖ < A.formal.fastRadius) :
    ‖A.formal.formalTail true (.right 0) 0 0
        (residualInnerFormalArguments S z (additiveBComplexBounded C w) u, E)‖ ≤
      T.stateRadius / 8 := by
  set y := additiveBComplexBounded C w
  set X := residualInnerFormalArguments S z y u
  obtain ⟨ho_form, _, _, _, _, hstate64, hfast2⟩ := commonRadii_bounds P
  have hc'_small : c' ≤ 1 / 4096 := hcc.trans (additiveBChargeCoreFraction_le_inv4096 _)
  have hPord_pos : 0 < P.ordinaryRadius := P.ordinaryRadius_positive
  obtain ⟨_, _, _, _, _, _, _, _, _, hy_η⟩ := boundedPoint_radii_bounds P hc' hcc hw
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨K_rem, c_rem, M_rem, hK_pos, hc_pos, hM_nn, hM_sum, hM_tsum, hrem⟩ :=
    A.formal.lateral_remainder true (.right 0) 0 0
  let m : ℝ := max (max 4 (2 * T.geometry.threshold + 2))
    (max (1 / c_rem + 1) (K_rem ^ 2 / ε + 1))
  have hm_ge4 : 4 ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hm_pos : 0 < m := by linarith
  have hm_th : T.geometry.threshold < m / 2 := by
    have : 2 * T.geometry.threshold + 2 ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hm_4qR : 4 * (m / 2) < 4 * m := by linarith
  have hm_crem : (1 : ℝ) ≤ c_rem * m := by
    have h1 : 1 / c_rem + 1 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
    rw [mul_add, mul_div_cancel₀ _ hc_pos.ne', mul_one] at h2
    linarith
  have hm_err : K_rem ^ 2 * m⁻¹ ≤ ε := by
    have h1 : K_rem ^ 2 / ε + 1 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : K_rem ^ 2 < ε * m := by
      have := mul_lt_mul_of_pos_left (lt_of_lt_of_le (lt_add_one _) h1) hε
      rwa [mul_div_cancel₀ _ hε.ne'] at this
    rw [← div_eq_mul_inv, div_le_iff₀ hm_pos]
    exact h2.le
  let a_m := residualInnerSlowArguments S (m : ℂ) z y u
  have hm_norm : ‖(m : ℂ)‖ = m := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm_pos]
  have hm2_eq : ((m / 2 : ℝ) : ℂ) = (m : ℂ) / 2 := by push_cast; ring
  have hpt_eq : additiveBSlowPoint S ((m / 2 : ℝ) : ℂ) (m : ℂ) a_m =
      residualInnerPoint S (m : ℂ) z y u := by
    dsimp only [a_m]
    unfold additiveBSlowPoint residualInnerPoint residualInnerSlowArguments
    ext1
    · ext1
      · exact hm2_eq
      · ext1
        · rfl
        · funext i
          dsimp only
          refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
          · simp only [Fin.append_left]
          · simp only [residualInnerAmplitudes, Fin.append_right]
    · rw [Fin.append_right, Fin.append_left]
  have ha_prof := residualInnerSlowArguments_profile_lt P hc' hcc C hz hw u hm_pos
  have ha_ord : ‖(fun i : Fin (1 + S.ordinaryDimension) =>
      a_m (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ <
      A.formal.ordinaryRadius := by
    rw [pi_norm_lt_iff A.formal.ordinaryRadius_positive]
    intro i
    have hslot : a_m (Fin.natAdd (S.slow.count + 1) i) =
        Fin.append (fun _ : Fin 1 => u) y.2.2.2.2.2 i := by
      simp [a_m, residualInnerSlowArguments, Fin.append_right]
    simp only [Pi.sub_apply, hslot, additiveBSlowCenter]
    refine Fin.addCases (fun i0 => ?_) (fun i1 => ?_) i
    · have hi0 : i0 = 0 := Subsingleton.elim i0 0
      subst hi0
      simp only [Fin.append_left]
      linarith
    · simp only [Fin.append_right]
      have hi1 : ‖y.2.2.2.2.2 i1 - (complexify S.parameterCenter) i1‖ ≤
          ‖y.2.2.2.2.2 - complexify S.parameterCenter‖ :=
        norm_le_pi_norm (y.2.2.2.2.2 - complexify S.parameterCenter) i1
      have : 7 / 4 * c' * P.ordinaryRadius ≤ 7 / 4 * (1 / 4096) * P.ordinaryRadius :=
        mul_le_mul_of_nonneg_right (by linarith) hPord_pos.le
      linarith
  have hm2_Icc : m / 2 ∈ Icc (m / 2) (4 * m) := ⟨le_rfl, by linarith⟩
  have hm_Icc : m ∈ Icc (m / 2) (4 * m) := ⟨by linarith, by linarith⟩
  have hrad_m2 := T.geometry.radial_room upper (m / 2) (4 * m) (m / 2) hm_th hm_4qR hm2_Icc
  have hrad_m := T.geometry.radial_room upper (m / 2) (4 * m) m hm_th hm_4qR hm_Icc
  have hm2_norm : ‖((m / 2 : ℝ) : ℂ)‖ = m / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hm_pos)]
  have hm2_inner : ((m / 2 : ℝ) : ℂ) ∈ T.geometry.innerRoom upper (m / 2) (4 * m) :=
    ⟨hrad_m2.1, by rw [hm2_norm]; linarith, by rw [hm2_norm]; linarith⟩
  have ha_param_box : (residualInnerPoint S (m : ℂ) z y u).1.2.2 ∈
      radialProfileBox S.slow (complexify S.parameterCenter)
        T.profileRadius T.parameterRadius (4 * m) := by
    refine ⟨?_, ?_⟩
    · have heq_fn : (fun i : Fin (S.slow.count + 1) =>
          (residualInnerPoint S (m : ℂ) z y u).1.2.2 (Fin.castAdd S.ordinaryDimension i) *
            (if 0 < additiveSlowWeight S.slow i then
              (Real.rpow (4 * m) (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)) =
          (fun i : Fin (S.slow.count + 1) =>
            a_m (Fin.castAdd (1 + S.ordinaryDimension) i) *
              (if 0 < additiveSlowWeight S.slow i then
                (Real.rpow (4 * m) (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)) := by
        funext i
        simp [a_m, residualInnerSlowArguments, residualInnerPoint, Fin.append_left]
      rw [heq_fn]
      exact ha_prof.trans (by linarith [A.formal.profileRoom, A.formal.profileRadius_positive])
    · have heq_ord : (fun i : Fin S.ordinaryDimension =>
          (residualInnerPoint S (m : ℂ) z y u).1.2.2 (Fin.natAdd (S.slow.count + 1) i)) =
          y.2.2.2.2.2 := by
        funext i
        simp [residualInnerPoint, residualInnerAmplitudes, Fin.append_right]
      rw [heq_ord]
      have hpar := (lt_min_iff.mp A.formal.ordinaryRoom).1
      have : 7 / 4 * c' * P.ordinaryRadius ≤ 7 / 4 * (1 / 4096) * P.ordinaryRadius :=
        mul_le_mul_of_nonneg_right (by linarith) hPord_pos.le
      linarith
  have hdom_m : additiveBSlowPoint S ((m / 2 : ℝ) : ℂ) (m : ℂ) a_m ∈
      additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
        upper (m / 2) (4 * m) := by
    rw [hpt_eq]
    refine ⟨?_, Or.inl (Or.inl hrad_m.1), ha_param_box,
      show ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius from by linarith⟩
    change (m : ℂ) / 2 ∈ _
    rwa [← hm2_eq]
  have hpad_sub : Metric.ball (m : ℂ) (T.geometry.padding / 2 * ‖(m : ℂ)‖) ⊆
      additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle T.geometry.tilt
        (m / 2) (4 * m) upper := by
    refine (Metric.ball_subset_ball ?_).trans hrad_m.2
    rw [hm_norm, abs_of_pos hm_pos]
    exact mul_le_mul_of_nonneg_right (half_le_self T.geometry.padding_positive.le) hm_pos.le
  have hwork_m : additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius
      upper (m / 2) (4 * m) ((m / 2 : ℝ) : ℂ) (m : ℂ) a_m :=
    ⟨hdom_m, ⟨ha_prof, ha_ord⟩, hpad_sub⟩
  have hlog_m : T.geometry.logarithm upper (m / 2) (4 * m) (m : ℂ) = (Real.log m : ℂ) :=
    T.geometry.radial_logarithm upper (m / 2) (4 * m) m hm_th hm_4qR hm_Icc
  have hlog_m2 : T.geometry.logarithm upper (m / 2) (4 * m) ((m / 2 : ℝ) : ℂ) =
      (Real.log (m / 2) : ℂ) :=
    T.geometry.radial_logarithm upper (m / 2) (4 * m) (m / 2) hm_th hm_4qR hm2_Icc
  have hlog_cm : Complex.log (m : ℂ) = (Real.log m : ℂ) := (Complex.ofReal_log hm_pos.le).symm
  have hlog_c2 : Complex.log 2 = (Real.log 2 : ℂ) :=
    (show ((2 : ℝ) : ℂ) = 2 by norm_num) ▸
      (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm
  have hlog_diff : (Real.log m : ℂ) - (Real.log (m / 2) : ℂ) = Complex.log 2 := by
    rw [hlog_c2, ← Complex.ofReal_sub, Real.log_div hm_pos.ne' (by norm_num)]
    push_cast; ring
  have hformal_eq : additiveBFormalArguments T.geometry S upper (m / 2) (4 * m)
      (additiveBSlowPoint S ((m / 2 : ℝ) : ℂ) (m : ℂ) a_m) = X := by
    rw [hpt_eq]
    unfold additiveBFormalArguments X residualInnerFormalArguments lateralSlowProfiles
      residualInnerPoint residualInnerAmplitudes
    dsimp only
    rw [← hm2_eq, hlog_m, hlog_m2, hlog_diff]
    ext i
    refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
    · simp only [Fin.append_left]
      refine Fin.addCases (fun j => ?_) (fun k => ?_) i1
      · have hw_eq : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
          simp [additiveSlowWeight, Fin.append_left]
        simp only [Fin.append_left, hw_eq]
        by_cases hlt0 : S.slow.exponent j < 0
        · have hn0 : ¬ (0 < S.slow.exponent j) := not_lt_of_gt hlt0
          simp only [hlt0, hn0, ↓reduceIte, mul_one]
          rw [mul_assoc, ← Complex.exp_add]
          have hsum0 : -((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2 +
              ((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2 = 0 := by ring
          rw [hsum0, Complex.exp_zero, mul_one]
        · simp only [hlt0, ↓reduceIte]
          by_cases hgt0 : 0 < S.slow.exponent j
          · simp only [hgt0, ↓reduceIte]
            rw [hlog_cm, mul_assoc, mul_assoc, ← Complex.exp_add]
            have hsum0 : -((S.slow.exponent j : ℚ) : ℂ) * (Real.log m : ℂ) +
                ((S.slow.exponent j : ℚ) : ℂ) * (Real.log m : ℂ) = 0 := by ring
            rw [hsum0, Complex.exp_zero, mul_one]
          · have heq0 : S.slow.exponent j = 0 :=
              le_antisymm (not_lt.mp hgt0) (not_lt.mp hlt0)
            simp [heq0]
      · have hk0 : k = 0 := Subsingleton.elim k 0
        subst hk0
        have hw_eq : additiveSlowWeight S.slow (Fin.natAdd S.slow.count 0) = -1 := by
          simp [additiveSlowWeight, Fin.append_right]
        have hn0 : ¬ (0 : ℚ) < -1 := by norm_num
        simp only [Fin.append_right, hw_eq, hn0, ↓reduceIte]
        rw [hlog_c2, mul_assoc]
        have hexp_inv : Complex.exp (((-1 : ℚ) : ℂ) * (Real.log 2 : ℂ)) = (2 : ℂ)⁻¹ := by
          have h1 : ((-1 : ℚ) : ℂ) * (Real.log 2 : ℂ) = -(Real.log 2 : ℂ) := by
            push_cast; ring
          rw [h1, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
          norm_num
        rw [hexp_inv]
        ring
    · simp only [Fin.append_right]
  have hE_lt' : ‖(E : ComplexSpace ((AdditiveBTailRequest.right (S := S) 0).dimension))‖ <
      A.formal.fastRadius := hE_lt
  have hact_sum := A.formal.actual_tail_sum true (.right 0) 0 upper (m / 2) (4 * m)
    ((m / 2 : ℝ) : ℂ) (m : ℂ) a_m E hm_th hm_4qR hwork_m hE_lt'
  have hact_val : (AdditiveBTailRequest.right (S := S) 0).actual T true 0 upper (m / 2) (4 * m)
      (additiveBSlowPoint S ((m / 2 : ℝ) : ℂ) (m : ℂ) a_m) E =
      T.rightTail true 0 upper (m / 2) (4 * m) (residualInnerPoint S (m : ℂ) z y u) E := by
    rw [hpt_eq]
    simp only [AdditiveBTailRequest.actual, iteratedDeriv_zero]
  rw [hact_val] at hact_sum
  have hform_sum := A.formal.formal_tail_sum true (.right 0) 0 0 X E hX_box hE_lt'
  have hdiff_sum := hact_sum.sub hform_sum
  have hterm_bd : ∀ ν : Fin (AdditiveBTailRequest.right (S := S) 0).dimension → ℕ,
      ‖T.entry ⟨true, (AdditiveBTailRequest.right 0).index ν, 0⟩ upper (m / 2) (4 * m)
          (additiveBSlowPoint S ((m / 2 : ℝ) : ℂ) (m : ℂ) a_m) * fastMonomial E ν -
        additiveBFormalEntry A.formal.coefficient
          ⟨true, (AdditiveBTailRequest.right 0).index ν, 0⟩ 0 X * fastMonomial E ν‖ ≤
      (M_rem 1 ν * A.formal.fastRadius ^ additiveFastDegree ν) * m⁻¹ := by
    intro ν
    have hm_crem_nat : ((1 : ℕ) : ℝ) ≤ c_rem * m := by simpa using hm_crem
    have hr1 := hrem upper (m / 2) (4 * m) ((m / 2 : ℝ) : ℂ) (m : ℂ) a_m [] 1 ν
      hm_th hm_4qR (by simp) le_rfl (by rw [hm_norm]; exact hm_crem_nat) hwork_m
    have hpart1 : additiveBSlowPartial T A.formal.coefficient
        ⟨true, (AdditiveBTailRequest.right 0).index ν, 0⟩ 1
        upper (m / 2) (4 * m) (additiveBSlowPoint S ((m / 2 : ℝ) : ℂ) (m : ℂ) a_m) =
        additiveBFormalEntry A.formal.coefficient
          ⟨true, (AdditiveBTailRequest.right 0).index ν, 0⟩ 0 X := by
      unfold additiveBSlowPartial
      rw [Finset.sum_range_one, pow_zero, one_mul, hformal_eq]
    have hrpow_inv : Real.rpow ‖(m : ℂ)‖
        ((radialJetWeight S.slow
          ([] : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)))) : ℝ) - ((1 : ℕ) : ℝ)) =
        m⁻¹ := by
      rw [hm_norm]
      have hw0 : (radialJetWeight S.slow
          ([] : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)))) : ℝ) = 0 := by
        simp [radialJetWeight]
      rw [hw0, Nat.cast_one, zero_sub]
      change m ^ (-1 : ℝ) = m⁻¹
      exact Real.rpow_neg_one m
    have hjet_eq : complexProfileJet [] (fun a =>
        T.entry ⟨true, (AdditiveBTailRequest.right 0).index ν, 0⟩ upper (m / 2) (4 * m)
          (additiveBSlowPoint S ((m / 2 : ℝ) : ℂ) (m : ℂ) a) -
        additiveBSlowPartial T A.formal.coefficient
          ⟨true, (AdditiveBTailRequest.right 0).index ν, 0⟩ 1
          upper (m / 2) (4 * m) (additiveBSlowPoint S ((m / 2 : ℝ) : ℂ) (m : ℂ) a)) a_m =
        T.entry ⟨true, (AdditiveBTailRequest.right 0).index ν, 0⟩ upper (m / 2) (4 * m)
          (additiveBSlowPoint S ((m / 2 : ℝ) : ℂ) (m : ℂ) a_m) -
        additiveBFormalEntry A.formal.coefficient
          ⟨true, (AdditiveBTailRequest.right 0).index ν, 0⟩ 0 X := by
      dsimp only [complexProfileJet]
      rw [hpart1]
    rw [hjet_eq, hrpow_inv] at hr1
    have hmon_bd : ‖fastMonomial E ν‖ ≤ A.formal.fastRadius ^ additiveFastDegree ν := by
      dsimp only [AdditiveBTailRequest.dimension, additiveFastDegree] at ν ⊢
      exact fastMonomial_norm_le A.formal.fastRadius_positive.le hE_lt.le ν
    rw [← sub_mul, norm_mul]
    calc ‖T.entry ⟨true, (AdditiveBTailRequest.right 0).index ν, 0⟩ upper (m / 2) (4 * m)
            (additiveBSlowPoint S ((m / 2 : ℝ) : ℂ) (m : ℂ) a_m) -
          additiveBFormalEntry A.formal.coefficient
            ⟨true, (AdditiveBTailRequest.right 0).index ν, 0⟩ 0 X‖ *
          ‖fastMonomial E ν‖
        ≤ (M_rem 1 ν * m⁻¹) * A.formal.fastRadius ^ additiveFastDegree ν :=
          mul_le_mul hr1 hmon_bd (norm_nonneg _)
            (mul_nonneg (hM_nn 1 ν) (inv_nonneg.mpr hm_pos.le))
      _ = (M_rem 1 ν * A.formal.fastRadius ^ additiveFastDegree ν) * m⁻¹ := by ring
  have hmaj_sum : Summable (fun ν => (M_rem 1 ν * A.formal.fastRadius ^ additiveFastDegree ν) * m⁻¹) :=
    (hM_sum 1).mul_right m⁻¹
  have hdiff_norm : ‖T.rightTail true 0 upper (m / 2) (4 * m)
        (residualInnerPoint S (m : ℂ) z y u) E -
      A.formal.formalTail true (.right 0) 0 0 (X, E)‖ ≤ ε := by
    have hts : ‖T.rightTail true 0 upper (m / 2) (4 * m)
          (residualInnerPoint S (m : ℂ) z y u) E -
        A.formal.formalTail true (.right 0) 0 0 (X, E)‖ ≤
        ∑' ν, (M_rem 1 ν * A.formal.fastRadius ^ additiveFastDegree ν) * m⁻¹ := by
      rw [← hdiff_sum.tsum_eq]
      exact (norm_tsum_le_tsum_norm hdiff_sum.summable.norm).trans
        (Summable.tsum_le_tsum hterm_bd hdiff_sum.summable.norm hmaj_sum)
    have hts_eq : (∑' ν, (M_rem 1 ν * A.formal.fastRadius ^ additiveFastDegree ν) * m⁻¹) ≤
        K_rem ^ 2 * m⁻¹ := by
      rw [tsum_mul_right]
      have h1 := hM_tsum 1
      simp only [Nat.reduceAdd, Nat.factorial_one, Nat.cast_one, mul_one] at h1
      exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hm_pos.le)
    exact hts.trans (hts_eq.trans hm_err)
  have hact_bd : ‖T.rightTail true 0 upper (m / 2) (4 * m)
      (residualInnerPoint S (m : ℂ) z y u) E‖ ≤ T.stateRadius / 8 := by
    rw [← hpt_eq]
    exact (T.pure_left_small upper (m / 2) (4 * m) _ E hm_th hm_4qR hdom_m
      (hE_lt.trans (by linarith [A.formal.fastRadius_positive]))).1
  calc ‖A.formal.formalTail true (.right 0) 0 0 (X, E)‖
      = ‖T.rightTail true 0 upper (m / 2) (4 * m) (residualInnerPoint S (m : ℂ) z y u) E -
          (T.rightTail true 0 upper (m / 2) (4 * m) (residualInnerPoint S (m : ℂ) z y u) E -
            A.formal.formalTail true (.right 0) 0 0 (X, E))‖ := by congr 1; ring
    _ ≤ ‖T.rightTail true 0 upper (m / 2) (4 * m) (residualInnerPoint S (m : ℂ) z y u) E‖ +
          ‖T.rightTail true 0 upper (m / 2) (4 * m) (residualInnerPoint S (m : ℂ) z y u) E -
            A.formal.formalTail true (.right 0) 0 0 (X, E)‖ := norm_sub_le _ _
    _ ≤ T.stateRadius / 8 + ε := add_le_add hact_bd hdiff_norm

/-- Tightened pure-left inverse factor `I_H0`: on the room with amplitude cap
`P.ordinaryRadius / T.stateRadius * A.formal.fastRadius`, `u_dummy 0 0` is linked to a
`SlowChargeInner` factor whose actual and order-`0` formal values stay within
`P.ordinaryRadius / 8` of `S.stateCenter`. -/
theorem exists_pureLeftFactor_ordinary
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) (n : ℕ)
    (u_dummy : ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ → ℝ → ℂ) (T₁ : ℝ)
    (hflow : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc)
        (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc) upper → T₁ < ‖Q‖ →
      ∀ w ∈ additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)),
      ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
        IsDummyTruncatedFlow T n upper R q Q (additiveBComplexBounded C w)
          (u_dummy R q Q (additiveBComplexBounded C w))) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let α₀ := additiveBChargeAngle0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    ∃ I : SlowChargeInner d r θ₀ α₀ room upper,
      (∀ R q z w, InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
        ‖I.inner R q z w - (S.stateCenter : ℂ)‖ ≤ P.ordinaryRadius / 8) ∧
      (∀ z w, ‖z‖ < I.formalRadius → w ∈ room →
        ‖I.innerFormal 0 z w - (S.stateCenter : ℂ)‖ ≤ P.ordinaryRadius / 8) ∧
      SlowChargeInnerLink s₀ I
        (fun R q Q w => u_dummy R q Q (additiveBComplexBounded C w) 0 0) := by
  intro d r θ₀ α₀ s₀ room
  obtain ⟨G, hGc, hGr, hGf, hGi, hGF, hG⟩ :=
    exists_residualInnerParam P hc' hcc Pc C upper true 0
  obtain ⟨_, _, _, T₀, hact⟩ := residualPureLeft_small P hc' hcc Pc C upper
  obtain ⟨ho_form, hres_ord, hp_form, _, _, hstate64, hfast2⟩ := commonRadii_bounds P
  have hd : 0 < d := additiveBDenominator_pos S
  have hr : additiveAChargeRadius d ≤ r := le_of_eq rfl
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (additiveBChargeRadius_ge_sixteen d)
  have hθ₀ : 2 ≤ θ₀ := le_trans (by norm_num) (le_max_left 3 Pc.threshold)
  have hroom : IsOpen room := additiveBChargeRoom_isOpen C _ _ _
  have hc'_small : c' ≤ 1 / 4096 := hcc.trans (additiveBChargeCoreFraction_le_inv4096 _)
  have hPord_pos : 0 < P.ordinaryRadius := P.ordinaryRadius_positive
  have hTs_pos : 0 < T.stateRadius := T.stateRadius_positive
  have hAf_pos : 0 < A.formal.fastRadius := A.formal.fastRadius_positive
  have hρP_pos : 0 < P.ordinaryRadius / 2 := half_pos hPord_pos
  have hρP_le : P.ordinaryRadius / 2 ≤ G.radius := by
    rw [hGr]
    linarith
  let GP := G.restrictRadius (P.ordinaryRadius / 2) hρP_pos hρP_le
  have hGP_link := G.link_restrictRadius (P.ordinaryRadius / 2) hρP_pos hρP_le hG
  have hB := additiveBComplexBounded_analytic C
  have hzin : AnalyticOnNhd ℂ (fun w : ComplexSpace a => (additiveBComplexBounded C w).2.2.2.2.1) room :=
    fun w _ => analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp
      (analyticAt_snd.comp (hB w (mem_univ w))))))
  have hschwarz_num : ∀ {e : ComplexSpace S.left.count},
      ‖e‖ < 7 / 4 * c' * (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) →
      2 * (T.stateRadius / 8) / A.formal.fastRadius * ‖e‖ ≤ P.ordinaryRadius / 32 := by
    intro e he
    have hcoef_pos : 0 < 2 * (T.stateRadius / 8) / A.formal.fastRadius := by positivity
    calc 2 * (T.stateRadius / 8) / A.formal.fastRadius * ‖e‖
        ≤ 2 * (T.stateRadius / 8) / A.formal.fastRadius *
            (7 / 4 * c' * (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)) :=
          mul_le_mul_of_nonneg_left he.le hcoef_pos.le
      _ = 7 / 16 * c' * P.ordinaryRadius := by
          field_simp [hTs_pos.ne', hAf_pos.ne']
          ring
      _ ≤ 7 / 16 * (1 / 4096) * P.ordinaryRadius :=
          mul_le_mul_of_nonneg_right (by linarith) hPord_pos.le
      _ ≤ P.ordinaryRadius / 32 := by linarith
  have hzc' : ∀ w ∈ room, ‖(additiveBComplexBounded C w).2.2.2.2.1 - GP.center‖ ≤ GP.radius / 16 := by
    intro w hw
    change ‖(additiveBComplexBounded C w).2.2.2.2.1 - G.center‖ ≤ (P.ordinaryRadius / 2) / 16
    rw [hGc]
    obtain ⟨_, _, _, _, _, _, _, _, hy_z, _⟩ := boundedPoint_radii_bounds P hc' hcc hw
    calc ‖(additiveBComplexBounded C w).2.2.2.2.1 - (S.stateCenter : ℂ)‖
        ≤ 7 / 4 * c' * P.ordinaryRadius := hy_z.le
      _ ≤ 7 / 4 * (1 / 4096) * P.ordinaryRadius :=
          mul_le_mul_of_nonneg_right (by linarith) hPord_pos.le
      _ ≤ (P.ordinaryRadius / 2) / 16 := by linarith
  have hrightTail_schwarz : ∀ {q₀ R₀ : ℝ} {x : AdditiveBPoint S} {w : ComplexSpace a},
      w ∈ room → T.geometry.threshold < q₀ → 4 * q₀ < R₀ →
      x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
        upper q₀ R₀ →
      ‖T.rightTail true 0 upper q₀ R₀ x (additiveBComplexBounded C w).2.2.1‖ ≤
        P.ordinaryRadius / 32 := by
    intro q₀ R₀ x w hw hq_th h4qR hx
    obtain ⟨_, _, _, he_ord, he_f8, _, _, _, _, _⟩ := boundedPoint_radii_bounds P hc' hcc hw
    have han_E : AnalyticOnNhd ℂ (fun E => T.rightTail true 0 upper q₀ R₀ x E)
        (Metric.ball 0 T.fastRadius) := by
      intro E hE
      have hdomE : (x, E) ∈ {p : AdditiveBPoint S × ComplexSpace S.left.count |
          p.1 ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
            T.stateRadius upper q₀ R₀ ∧ ‖p.2‖ < T.fastRadius} :=
        ⟨hx, by simpa [Metric.mem_ball] using hE⟩
      exact (T.right_tail_analytic true 0 upper q₀ R₀ hq_th h4qR (x, E) hdomE).comp
        (analyticAt_const.prod analyticAt_id)
    have h0_E := rightTail_true_zero_at_zero T upper hq_th h4qR hx
    have hbd_E : ∀ E ∈ Metric.ball (0 : ComplexSpace S.left.count) T.fastRadius,
        ‖T.rightTail true 0 upper q₀ R₀ x E‖ ≤ T.stateRadius / 8 :=
      fun E hE => (T.pure_left_small upper q₀ R₀ x E hq_th h4qR hx
        (by simpa [Metric.mem_ball] using hE)).1
    have he_q : ‖(additiveBComplexBounded C w).2.2.1‖ ≤ T.fastRadius / 4 := by linarith
    have hlip := holo_zero_lip T.fastRadius_positive (by positivity) han_E h0_E hbd_E he_q
    have hdiv_le : 2 * (T.stateRadius / 8) / T.fastRadius ≤
        2 * (T.stateRadius / 8) / A.formal.fastRadius :=
      div_le_div_of_nonneg_left (by positivity) hAf_pos (by linarith)
    calc ‖T.rightTail true 0 upper q₀ R₀ x (additiveBComplexBounded C w).2.2.1‖
        ≤ 2 * (T.stateRadius / 8) / T.fastRadius * ‖(additiveBComplexBounded C w).2.2.1‖ := hlip
      _ ≤ 2 * (T.stateRadius / 8) / A.formal.fastRadius *
            ‖(additiveBComplexBounded C w).2.2.1‖ :=
          mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _)
      _ ≤ P.ordinaryRadius / 32 := hschwarz_num he_ord
  have hsmall : ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ),
      InnerValid θ₀ α₀ upper d r R q z → w ∈ room → u ∈ Metric.ball GP.center GP.radius →
      ‖GP.inner R q z w u‖ ≤ GP.radius / 8 := by
    intro R q z w u hv hw hu
    change ‖G.inner R q z w u‖ ≤ (P.ordinaryRadius / 2) / 8
    rw [hGi]
    obtain ⟨hadm, hor⟩ := residualModuli_admissible Pc hv.1 hv.2.1
    have hu_T : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by
      have hu' : ‖u - G.center‖ < P.ordinaryRadius / 2 := by
        simpa [GP, SlowChargeInnerParam.restrictRadius, Metric.mem_ball, dist_eq_norm] using hu
      rw [hGc] at hu'
      linarith
    have hmem := (residualInnerPoint_mem P hc' hcc Pc C upper R _ _ q z w u hv hw hadm hor hu_T).1
    exact (hrightTail_schwarz hw hadm.1 hadm.2.2.2 hmem).trans (by linarith)
  have hsmall0 : ∀ (z : ℂ) (w : ComplexSpace a) (u : ℂ),
      ‖z‖ < GP.formalRadius → w ∈ room → u ∈ Metric.ball GP.center GP.radius →
      ‖GP.innerFormal 0 z w u‖ ≤ GP.radius / 8 := by
    intro z w u hz hw hu
    change ‖G.innerFormal 0 z w u‖ ≤ (P.ordinaryRadius / 2) / 8
    change ‖z‖ < G.formalRadius at hz
    rw [hGf] at hz
    rw [hGF]
    set y := additiveBComplexBounded C w
    set X := residualInnerFormalArguments S z y u
    have hu_ord : ‖u - (S.stateCenter : ℂ)‖ < P.ordinaryRadius / 2 := by
      have hu' : ‖u - G.center‖ < P.ordinaryRadius / 2 := by
        simpa [GP, SlowChargeInnerParam.restrictRadius, Metric.mem_ball, dist_eq_norm] using hu
      rwa [hGc] at hu'
    have hX_box : X ∈ additiveBFormalBox S (4 * A.formal.profileRadius) (4 * A.formal.ordinaryRadius) := by
      let R_dum : ℝ := θ₀ + 1
      let q_dum : ℂ := (R_dum : ℂ)
      have hα_pos : 0 < α₀ := additiveBChargeAngle0_pos Pc
      have hR_pos : 0 < R_dum := by dsimp [R_dum]; linarith
      have hq_norm : ‖q_dum‖ = R_dum := by
        simp [q_dum, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
      have hqin_dum : q_dum ∈ additiveInnerRoom θ₀ α₀ upper := by
        refine ⟨by simp [q_dum, R_dum], ?_⟩
        have hre : q_dum.re = R_dum := by simp [q_dum]
        have him : (if upper then q_dum.im else -q_dum.im) = 0 := by simp [q_dum]
        rw [hre, him]
        linarith [mul_pos hα_pos hR_pos]
      have hv_dum : InnerValid θ₀ α₀ upper d r R_dum q_dum 0 := by
        refine ⟨hqin_dum, ?_, ?_, ?_⟩
        · rw [hq_norm]; linarith
        · simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hr_pos
        · rw [norm_zero, zero_pow hd.ne', zero_mul, hq_norm]; positivity
      obtain ⟨hadm_dum, hor_dum⟩ := residualModuli_admissible Pc hv_dum.1 hv_dum.2.1
      have hu_res : u ∈ Metric.ball (S.stateCenter : ℂ) (residualStateRadius A) := by
        rw [Metric.mem_ball, dist_eq_norm]
        linarith
      exact (residualInnerPoint_working P hc' hcc Pc C upper R_dum _ _ q_dum 0 w u
        hv_dum hw hadm_dum hor_dum hu_res).2.2.2 z hz
    let g_F : ComplexSpace S.left.count → ℂ :=
      fun E => A.formal.formalTail true (.right 0) 0 0 (X, E)
    have han_F : AnalyticOnNhd ℂ g_F (Metric.ball 0 A.formal.fastRadius) := by
      intro E hE
      have hE_lt : ‖(E : ComplexSpace ((AdditiveBTailRequest.right (S := S) 0).dimension))‖ <
          A.formal.fastRadius := by simpa [Metric.mem_ball] using hE
      have hdomE : (X, (E : ComplexSpace ((AdditiveBTailRequest.right (S := S) 0).dimension))) ∈
          {p : AdditiveBSlowArguments S ×
              ComplexSpace ((AdditiveBTailRequest.right (S := S) 0).dimension) |
            p.1 ∈ additiveBFormalBox S (4 * A.formal.profileRadius) (4 * A.formal.ordinaryRadius) ∧
            ‖p.2‖ < A.formal.fastRadius} :=
        ⟨hX_box, hE_lt⟩
      exact (A.formal.formal_tail_analytic true (.right 0) 0 0 (X, E) hdomE).comp
        (analyticAt_const.prod analyticAt_id)
    have h0_F : g_F 0 = 0 := by
      have h0_lt : ‖(0 : ComplexSpace ((AdditiveBTailRequest.right (S := S) 0).dimension))‖ <
          A.formal.fastRadius := by simpa using hAf_pos
      have hsum := A.formal.formal_tail_sum true (.right 0) 0 0 X 0 hX_box h0_lt
      have hterm0 : ∀ ν : Fin S.left.count → ℕ,
          additiveBFormalEntry A.formal.coefficient ⟨true, Fin.append ν 0, 0⟩ 0 X *
            fastMonomial 0 ν = 0 := by
        intro ν
        by_cases hν : ν = 0
        · subst hν
          have himb : additiveImbalance S (Fin.append (0 : Fin S.left.count → ℕ) 0) = 0 := by
            simp [additiveImbalance, additiveLeftCharge, additiveRightCharge]
          have hent : additiveBFormalEntry A.formal.coefficient ⟨true, Fin.append 0 0, 0⟩ 0 X = 0 := by
            unfold additiveBFormalEntry
            simp [A.formal.transform_support _ 0 _ himb]
          rw [hent, zero_mul]
        · obtain ⟨i, hi⟩ := Function.ne_iff.mp hν
          have hmon : fastMonomial (0 : ComplexSpace S.left.count) ν = 0 := by
            unfold fastMonomial
            exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
          rw [hmon, mul_zero]
      have hfun0 : (fun ν : Fin (AdditiveBTailRequest.right (S := S) 0).dimension → ℕ =>
          additiveBFormalEntry A.formal.coefficient
            ⟨true, (AdditiveBTailRequest.right 0).index ν, 0⟩ 0 X * fastMonomial 0 ν) =
          fun _ => 0 := funext hterm0
      rw [hfun0] at hsum
      exact hsum.unique hasSum_zero
    have hbd_F : ∀ E ∈ Metric.ball (0 : ComplexSpace S.left.count) A.formal.fastRadius,
        ‖g_F E‖ ≤ T.stateRadius / 8 :=
      fun E hE => formalTail_true_right_zero_norm_le P hc' hcc C upper hz hw hu_ord hX_box
        (by simpa [Metric.mem_ball] using hE)
    obtain ⟨_, _, _, he_ord, he_f8, _, _, _, _, _⟩ := boundedPoint_radii_bounds P hc' hcc hw
    have he_q : ‖y.2.2.1‖ ≤ A.formal.fastRadius / 4 := by linarith
    have hlip := holo_zero_lip hAf_pos (by positivity) han_F h0_F hbd_F he_q
    exact (hlip.trans (hschwarz_num he_ord)).trans (by linarith)
  have hh : ∃ T₂ : ℝ, ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T₂ < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ‖u_dummy R q Q (additiveBComplexBounded C w) 0 0 - GP.center‖ ≤ GP.radius / 4 ∧
          u_dummy R q Q (additiveBComplexBounded C w) 0 0 +
            T.rightTail true 0 upper ‖q‖ (16 * R)
              (passagePointB S q Q q (additiveBComplexBounded C w)
                (u_dummy R q Q (additiveBComplexBounded C w) 0 0))
              (additiveBComplexBounded C w).2.2.1 =
            (additiveBComplexBounded C w).2.2.2.2.1 := by
    refine ⟨max T₀ T₁, fun q Q hqQ hT w hw R hR₁ hR₂ hqR => ?_⟩
    set y := additiveBComplexBounded C w
    set u := u_dummy R q Q y
    have hfl := (isDummyTruncatedFlow_iff T n upper R q Q y u).mp
      (hflow q Q hqQ (lt_of_le_of_lt (le_max_right _ _) hT) w hw R hR₁ hR₂)
    obtain ⟨-, -, hrest⟩ := hfl
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * dummyRadius T n Q) :=
      Metric.mem_ball_self (by linarith [dummyRadius_pos T n Q])
    obtain ⟨hinit, hbd⟩ := hrest 0 h0
    have hstate : ‖u 0 0 - (S.stateCenter : ℂ)‖ < T.stateRadius := by
      have := (hbd 0 (left_mem_Icc.mpr zero_le_one)).1
      linarith
    obtain ⟨hthr, hqR16, he, hpt⟩ :=
      hact q Q hqQ (lt_of_le_of_lt (le_max_left _ _) hT) w hw R hR₁ hR₂ hqR
    obtain ⟨hmem, _⟩ := hpt (u 0 0) hstate
    have hzero := innerTransformB_zero T n upper hthr hqR16 q Q y (u 0 0) hmem he
    have heq : u 0 0 + T.rightTail true 0 upper ‖q‖ (16 * R) (passagePointB S q Q q y (u 0 0)) y.2.2.1 =
        y.2.2.2.2.1 := by
      rw [← hzero]; exact hinit
    refine ⟨?_, heq⟩
    change ‖u 0 0 - G.center‖ ≤ (P.ordinaryRadius / 2) / 4
    have hzin_bd := hzc' w hw
    change ‖y.2.2.2.2.1 - G.center‖ ≤ (P.ordinaryRadius / 2) / 16 at hzin_bd
    have htail_bd := hrightTail_schwarz hw hthr hqR16 hmem
    calc ‖u 0 0 - G.center‖
        = ‖(y.2.2.2.2.1 - G.center) -
            T.rightTail true 0 upper ‖q‖ (16 * R) (passagePointB S q Q q y (u 0 0)) y.2.2.1‖ := by
          congr 1; rw [← heq]; ring
      _ ≤ ‖y.2.2.2.2.1 - G.center‖ +
            ‖T.rightTail true 0 upper ‖q‖ (16 * R) (passagePointB S q Q q y (u 0 0)) y.2.2.1‖ :=
          norm_sub_le _ _
      _ ≤ (P.ordinaryRadius / 2) / 16 + P.ordinaryRadius / 32 := add_le_add hzin_bd htail_bd
      _ ≤ (P.ordinaryRadius / 2) / 4 := by linarith
  obtain ⟨I, hIin, hIform, hIlink⟩ := SlowChargeInnerParam.exists_inverse hd hr hθ₀ hroom GP
    (fun w => (additiveBComplexBounded C w).2.2.2.2.1) hzin hzc' hsmall hsmall0 hGP_link hh
  refine ⟨I, fun R q z w hv hw => ?_, fun z w hz hw => ?_, hIlink⟩
  · have h1 := (hIin R q z w hv hw).1
    change ‖I.inner R q z w - G.center‖ ≤ (P.ordinaryRadius / 2) / 4 at h1
    rw [hGc] at h1
    linarith
  · have h1 := (hIform z w hz hw).1
    change ‖I.innerFormal 0 z w - G.center‖ ≤ (P.ordinaryRadius / 2) / 4 at h1
    rw [hGc] at h1
    linarith

end Hilbert16.AdditiveB
