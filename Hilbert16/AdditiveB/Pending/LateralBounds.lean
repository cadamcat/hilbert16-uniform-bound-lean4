import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.Pending.AnchorGeometry
import Hilbert16.AdditiveA.Pending.JetWeightBound
import Hilbert16.AdditiveB.FormalParts
import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.AdditiveB.Pending.AnchoredJets
import Hilbert16.AdditiveB.Pending.FarAnchors
import Hilbert16.AdditiveB.Pending.ResidualEntryAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Entry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Weighted jet bounds of the actual residual entries -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Metric
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma analyticOnNhd_additiveBSlowPoint_lateral (S : AdditiveBSpec) (q w : ℂ) :
    AnalyticOnNhd ℂ (fun z : AdditiveBSlowArguments S => additiveBSlowPoint S q w z)
      Set.univ := by
  have h_coord (j : Fin (S.slow.count + 1 + S.ordinaryDimension)) :
      AnalyticOnNhd ℂ (fun z : AdditiveBSlowArguments S =>
        Fin.append (fun i => z (Fin.castAdd (1 + S.ordinaryDimension) i))
          (fun i => z (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))) j) Set.univ := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [Fin.append_left]
      exact (ContinuousLinearMap.proj (R := ℂ)
        (Fin.castAdd (1 + S.ordinaryDimension) k) :
          AdditiveBSlowArguments S →L[ℂ] ℂ).analyticOnNhd Set.univ
    · simp only [Fin.append_right]
      exact (ContinuousLinearMap.proj (R := ℂ)
        (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 k)) :
          AdditiveBSlowArguments S →L[ℂ] ℂ).analyticOnNhd Set.univ
  have hpi := AnalyticOnNhd.pi h_coord
  have h1 : AnalyticOnNhd ℂ (fun z : AdditiveBSlowArguments S =>
      (q, w, Fin.append (fun i => z (Fin.castAdd (1 + S.ordinaryDimension) i))
        (fun i => z (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))))) Set.univ :=
    analyticOnNhd_const.prod (analyticOnNhd_const.prod hpi)
  have h2 : AnalyticOnNhd ℂ (fun z : AdditiveBSlowArguments S =>
      z (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension (0 : Fin 1))))
      Set.univ :=
    (ContinuousLinearMap.proj (R := ℂ)
      (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension (0 : Fin 1))) :
      AdditiveBSlowArguments S →L[ℂ] ℂ).analyticOnNhd Set.univ
  exact h1.prod h2

private lemma residualSlowPoint_parameter_norm_le (S : AdditiveBSpec)
    (z : AdditiveBSlowArguments S) :
    ‖(fun i : Fin S.ordinaryDimension =>
        z (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i)) -
          (complexify S.parameterCenter) i)‖ ≤
      ‖(fun i : Fin (1 + S.ordinaryDimension) =>
        z (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ?_
  intro i
  have hcomp := norm_le_pi_norm
    ((fun i : Fin (1 + S.ordinaryDimension) =>
      z (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S)
    (Fin.natAdd 1 i)
  simpa [additiveBSlowCenter, Pi.sub_apply] using hcomp

private lemma residualSlowPoint_state_norm_le (S : AdditiveBSpec)
    (z : AdditiveBSlowArguments S) :
    ‖z (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension (0 : Fin 1))) -
        (S.stateCenter : ℂ)‖ ≤
      ‖(fun i : Fin (1 + S.ordinaryDimension) =>
        z (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ := by
  have hcomp := norm_le_pi_norm
    ((fun i : Fin (1 + S.ordinaryDimension) =>
      z (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S)
    (Fin.castAdd S.ordinaryDimension (0 : Fin 1))
  simpa [additiveBSlowCenter, Pi.sub_apply] using hcomp

private lemma residualSlowPoint_profile_fun (S : AdditiveBSpec) (q w : ℂ)
    (z : AdditiveBSlowArguments S) (R : ℝ) :
    (fun i : Fin (S.slow.count + 1) =>
      (additiveBSlowPoint S q w z).1.2.2 (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)) =
    (fun i : Fin (S.slow.count + 1) =>
      z (Fin.castAdd (1 + S.ordinaryDimension) i) *
        (if 0 < additiveSlowWeight S.slow i then
          (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)) := by
  funext i
  simp only [additiveBSlowPoint, Fin.append_left]

private lemma residualSlowPoint_parameter_fun (S : AdditiveBSpec) (q w : ℂ)
    (z : AdditiveBSlowArguments S) :
    (fun i : Fin S.ordinaryDimension =>
      (additiveBSlowPoint S q w z).1.2.2 (Fin.natAdd (S.slow.count + 1) i)) =
    (fun i : Fin S.ordinaryDimension =>
      z (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))) := by
  funext i
  simp only [additiveBSlowPoint, Fin.append_right]

private lemma residualSlowPoint_mem_domain {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (upper : Bool) (q R : ℝ)
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) (qArg w : ℂ)
    (hz : qArg ∈ T.geometry.innerRoom upper q R)
    (hw : w ∈ additivePolygon T.geometry.factor T.geometry.slope
      T.geometry.obstacle T.geometry.tilt q R upper)
    (a : AdditiveBSlowArguments S)
    (ha : a ∈ radialProfileBox S.slow (additiveBSlowCenter S) T.profileRadius
      (min T.parameterRadius (T.stateRadius / 8)) R) :
    additiveBSlowPoint S qArg w a ∈
      additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
        T.stateRadius upper q R := by
  let x := additiveBSlowPoint S qArg w a
  have hq0 : 0 < q := lt_trans (lt_trans zero_lt_one T.geometry.threshold_large) hq
  have hprofbox : ‖fun i : Fin (S.slow.count + 1) =>
      a (Fin.castAdd (1 + S.ordinaryDimension) i) *
        (if 0 < additiveSlowWeight S.slow i then
          (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ <
      T.profileRadius := by
    change _ ∧ _ < _ at ha
    exact ha.1
  have hparbox : ‖(fun i : Fin (1 + S.ordinaryDimension) =>
      a (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ <
      min T.parameterRadius (T.stateRadius / 8) := by
    change _ ∧ _ < _ at ha
    exact ha.2
  have hprof : ‖fun i : Fin (S.slow.count + 1) =>
      x.1.2.2 (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ <
      T.profileRadius := by
    rw [residualSlowPoint_profile_fun]
    exact hprofbox
  have hpar : ‖(fun i : Fin S.ordinaryDimension =>
      x.1.2.2 (Fin.natAdd (S.slow.count + 1) i)) -
        complexify S.parameterCenter‖ < T.parameterRadius := by
    rw [residualSlowPoint_parameter_fun]
    exact (residualSlowPoint_parameter_norm_le S a).trans_lt
      (lt_of_lt_of_le hparbox (min_le_left _ _))
  have hstate : ‖x.2 - (S.stateCenter : ℂ)‖ < T.stateRadius := by
    exact (residualSlowPoint_state_norm_le S a).trans_lt
      (lt_of_lt_of_le hparbox (min_le_right _ _ |>.trans (by nlinarith [T.stateRadius_positive])))
  refine ⟨hz, ?_, ?_, hstate⟩
  · change w ∈ T.geometry.domain upper q R
    exact Set.mem_union_left _ (Set.mem_union_left _ hw)
  · refine ⟨?_, hpar⟩
    simpa [x, additiveBParameterDomain, radialProfileBox] using hprof

private lemma residualSlowMajorant_summable {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (r : AdditiveBTailRequest S) :
    Summable (fun ν : Fin r.dimension → ℕ =>
      T.majorant (residualLeftPart (r.index ν)) (residualRightPart (r.index ν)) *
        T.fastRadius ^ additiveFastDegree ν) := by
  cases r with
  | left m =>
      simp only [AdditiveBTailRequest.dimension, AdditiveBTailRequest.index]
      have hleft (ν : Fin S.right.count → ℕ) : residualLeftPart (Fin.append m ν) = m := by
        funext i
        simp [residualLeftPart]
      have hright (ν : Fin S.right.count → ℕ) : residualRightPart (Fin.append m ν) = ν := by
        funext i
        simp [residualRightPart]
      simp_rw [hleft, hright]
      change Summable (fun ν : Fin S.right.count → ℕ =>
        T.majorant m ν * T.fastRadius ^ additiveFastDegree ν)
      simpa [additiveFastDegree, mul_comm] using T.rows_summable m
  | right n =>
      simp only [AdditiveBTailRequest.dimension, AdditiveBTailRequest.index]
      have hleft (ν : Fin S.left.count → ℕ) : residualLeftPart (Fin.append ν n) = ν := by
        funext i
        simp [residualLeftPart]
      have hright (ν : Fin S.left.count → ℕ) : residualRightPart (Fin.append ν n) = n := by
        funext i
        simp [residualRightPart]
      simp_rw [hleft, hright]
      change Summable (fun ν : Fin S.left.count → ℕ =>
        T.majorant ν n * T.fastRadius ^ additiveFastDegree ν)
      simpa [additiveFastDegree, mul_comm] using T.columns_summable n

private lemma residual_index_append_parts {S : AdditiveBSpec} (μ : AdditiveFastIndex S) :
    Fin.append (residualLeftPart μ) (residualRightPart μ) = μ := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [residualLeftPart, residualRightPart]

private theorem residual_weight_absorb {o q w wt WD : ℝ} (ho : 0 < o)
    (ho1 : o ≤ 1) (hq : 1 ≤ q) (hw : o * q / 2 ≤ w)
    (hwt : 0 ≤ wt) (hwtWD : wt ≤ WD) :
    (max w q) ^ wt ≤ (2 / o) ^ WD * w ^ wt ∧
      1 ≤ (2 / o) ^ WD * w ^ wt := by
  have hCpos : 0 < 2 / o := by positivity
  have hCge : 1 ≤ 2 / o := (le_div_iff₀ ho).2 (by linarith [ho1])
  have hWD : 0 ≤ WD := hwt.trans hwtWD
  have hOq : o ≤ o * q := by nlinarith [mul_le_mul_of_nonneg_left hq ho.le]
  have hhalf : o / 2 ≤ w := by nlinarith [hOq]
  have hwpos : 0 < w := (div_pos ho (by norm_num)).trans_le hhalf
  have hOqw : o * q ≤ 2 * w := by
    simpa [mul_comm] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).1 hw
  have hqle : q ≤ (2 / o) * w := by
    have hq' : q ≤ (2 * w) / o := (le_div_iff₀ ho).2 (by nlinarith [hOqw])
    calc
      q ≤ (2 * w) / o := hq'
      _ = (2 / o) * w := by field_simp [ne_of_gt ho]
  have hwl : w ≤ (2 / o) * w := by
    calc
      w = 1 * w := by ring
      _ ≤ (2 / o) * w := mul_le_mul_of_nonneg_right hCge hwpos.le
  have hmax : max w q ≤ (2 / o) * w := max_le hwl hqle
  constructor
  · calc
      (max w q) ^ wt ≤ ((2 / o) * w) ^ wt :=
        Real.rpow_le_rpow (le_trans hwpos.le (le_max_left w q)) hmax hwt
      _ = (2 / o) ^ wt * w ^ wt := Real.mul_rpow (le_of_lt hCpos) hwpos.le
      _ ≤ (2 / o) ^ WD * w ^ wt :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hCge hwtWD)
          (Real.rpow_nonneg hwpos.le wt)
  · by_cases hw1 : 1 ≤ w
    · calc
        1 = 1 * 1 := by ring
        _ ≤ (2 / o) ^ WD * w ^ wt :=
          mul_le_mul (Real.one_le_rpow hCge hWD) (Real.one_le_rpow hw1 hwt)
            (by norm_num) (by positivity)
    · have hwlt : w < 1 := lt_of_not_ge hw1
      have hRw : 1 ≤ (2 / o) * w := by
        calc
          1 = (2 / o) * (o / 2) := by field_simp [ne_of_gt ho]
          _ ≤ (2 / o) * w := mul_le_mul_of_nonneg_left hhalf (le_of_lt hCpos)
      have hwpow : w ^ WD ≤ w ^ wt :=
        Real.rpow_le_rpow_of_exponent_ge hwpos hwlt.le hwtWD
      have hprod : 1 ≤ (2 / o) ^ WD * w ^ WD := by
        calc
          1 ≤ ((2 / o) * w) ^ WD := Real.one_le_rpow hRw hWD
          _ = (2 / o) ^ WD * w ^ WD := Real.mul_rpow (le_of_lt hCpos) hwpos.le
      calc
        1 ≤ (2 / o) ^ WD * w ^ WD := hprod
        _ ≤ (2 / o) ^ WD * w ^ wt :=
          mul_le_mul_of_nonneg_left hwpow (Real.rpow_nonneg (le_of_lt hCpos) WD)

private lemma residual_working_polygon {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (ρ o : ℝ) (upper : Bool) (q R : ℝ)
    (qArg w : ℂ) (z : AdditiveBSlowArguments S)
    (hq : T.geometry.threshold < q) (hR : 4 * q < R)
    (hwork : additiveBSlowWorkingPoint T ρ o upper q R qArg w z) :
    w ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt q R upper := by
  have hq0 : 0 < q := lt_trans (lt_trans zero_lt_one T.geometry.threshold_large) hq
  have hq1 : 1 < q := lt_trans T.geometry.threshold_large hq
  have hR0 : 0 < R := by nlinarith
  have hfactor0 : 0 < T.geometry.factor := by linarith [T.geometry.factor_large]
  have hfactorR : 32 < T.geometry.factor * R := by
    have hR4 : 4 < R := by nlinarith [hq1, hR]
    have h8R : 8 * R < T.geometry.factor * R :=
      mul_lt_mul_of_pos_right T.geometry.factor_large hR0
    calc
      32 = 8 * 4 := by norm_num
      _ < 8 * R := by nlinarith
      _ < T.geometry.factor * R := h8R
  have hfactorRpos : 0 < T.geometry.factor * R := mul_pos hfactor0 hR0
  have hwdom : w ∈ T.geometry.domain upper q R := hwork.1.2.1
  have hwne : w ≠ 0 := by
    intro hw0
    change w ∈ additiveExtendedPolygon T.geometry.factor T.geometry.slope
      T.geometry.obstacle T.geometry.tilt T.geometry.vertexRadius q R upper at hwdom
    rcases hwdom with (hpoly | hleft) | hright
    · have hlast := hpoly.2.2.2
      have hbad : T.geometry.obstacle * q < 0 := by simpa [hw0] using hlast
      have hpos := mul_pos T.geometry.obstacle_positive hq0
      linarith
    · have hbad : T.geometry.factor * R < T.geometry.vertexRadius := by
        have hbad' : |T.geometry.factor| * |R| < T.geometry.vertexRadius := by
          simpa [hw0, dist_eq_norm, Complex.norm_real] using (Metric.mem_ball.mp hleft)
        rw [abs_of_pos hfactor0, abs_of_pos hR0] at hbad'
        exact hbad'
      linarith [T.geometry.vertexRadius_small]
    · have hbad : T.geometry.factor * R < T.geometry.vertexRadius := by
        have hbad' : |T.geometry.factor| * |R| < T.geometry.vertexRadius := by
          simpa [hw0, dist_eq_norm, Complex.norm_real] using (Metric.mem_ball.mp hright)
        rw [abs_of_pos hfactor0, abs_of_pos hR0] at hbad'
        exact hbad'
      linarith [T.geometry.vertexRadius_small]
  have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hwne
  have hpad : 0 < T.geometry.padding / 2 := div_pos T.geometry.padding_positive (by norm_num)
  have hrad : 0 < T.geometry.padding / 2 * ‖w‖ :=
    mul_pos hpad hnorm
  exact hwork.2.2 (Metric.mem_ball_self hrad)

/- Proof sketch (pattern of `Hilbert16.AdditiveA.lateral_bound_engine`, AdditiveA/LateralJets.lean:204).
`c D := 1 / 16`. Fix `T ρ o f`, `kind r d D`; `ρ₁ := T.profileRadius`,
`η₁ := min T.parameterRadius (T.stateRadius / 8)` (`ρ ≤ ρ₁ / 2`, `o ≤ η₁ / 2`), `A := 16`;
`c₁ M₁` from `residual_entry_far_anchors T kind r d`; `C` from
`residual_anchored_jets T.geometry S.slow (additiveBSlowCenter S) … (κ := c₁) D`.
Apply it with `E upper q R z w a := T.entry ⟨kind, r.index ν, d⟩ upper q R (additiveBSlowPoint S z w a)`
and `g := 0`: analyticity of `E` on the box of `(ρ₁, η₁, R₁)` (the slow point lies in the parameter
domain; `residual_entry_analytic` composed with the linear map `additiveBSlowPoint S z w`); the core
bound `Bc ν := d! (8 / T.stateRadius)^d T.majorant (parts of r.index ν)` at every point of that box
(Cauchy in the state on the circle of radius `T.stateRadius / 8`, `T.majorizes`); neighbours
`Kn ν := M₁ ν`. The working point gives `qArg ∈ innerRoom`, `w` in the polygon (centre of the padded
ball), the ball, and `z` in the box of `(ρ, o, R)`. Convert: `q ≤ 2 ‖w‖ / obstacle`
(`‖w‖ ≥ obstacle q / 2` on the polygon), so `(16 max ‖w‖ q)^wt ≤ (32 / obstacle)^(W D) ‖w‖^wt`, and
`exp (…) ≤ 1 ≤ (2 / obstacle)^(W D) ‖w‖^wt` (`‖w‖ > obstacle / 2`, `obstacle < 1`, `wt ≤ W D`,
`W := profileWeightSum S.slow`). So the bound holds with
`M ν := (Bc ν (max 1 (D / min (ρ₁/2) (η₁/2)))^D + C M₁ ν) (32 / obstacle)^(W D)`, summable on
`f ≤ T.fastRadius / 2` (`T.rows_summable` / `columns_summable` for the majorant part); `K := 1 + Σ'`. -/
set_option maxHeartbeats 8000000 in
/-- Weighted jet bounds of every actual residual transformation's fixed-side entries on rooms that
are a sixteenth of its own, with summable majorants on half its fast radius.
Source: `06-additive.tex:562–726`. -/
theorem residual_lateral_bounds : ∃ c : AdditiveBRoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (ρ o f : ℝ),
      0 < ρ → ρ ≤ c (additiveBRoomData S) * T.profileRadius →
      0 < o → o ≤ c (additiveBRoomData S) * min T.parameterRadius T.stateRadius →
      0 < f → f ≤ c (additiveBRoomData S) * T.fastRadius →
      ∀ kind (r : AdditiveBTailRequest S) d D, ∃ (K : ℝ) (M : (Fin r.dimension → ℕ) → ℝ),
        0 < K ∧ (∀ ν, 0 ≤ M ν) ∧
        Summable (fun ν => M ν * f ^ additiveFastDegree ν) ∧
        (∑' ν, M ν * f ^ additiveFastDegree ν) ≤ K ∧
        ∀ upper q R qArg w z word ν, T.geometry.threshold < q → 4 * q < R → word.length ≤ D →
        additiveBSlowWorkingPoint T ρ o upper q R qArg w z →
        ‖complexProfileJet word (fun a => T.entry ⟨kind, r.index ν, d⟩ upper q R
          (additiveBSlowPoint S qArg w a)) z‖ ≤ M ν * Real.rpow ‖w‖ (radialJetWeight S.slow word : ℝ) := by
  classical
  refine ⟨fun _ => (1 / 16 : ℝ), ?_, ?_⟩
  · intro D
    norm_num
  · intro S T ρ o f hρ hρc ho hoc hf hfc kind r d D
    have hρsmall : ρ ≤ (1 / 16 : ℝ) * T.profileRadius := by simpa using hρc
    have hosmall : o ≤ (1 / 16 : ℝ) * min T.parameterRadius T.stateRadius := by
      simpa using hoc
    have hfsmall : f ≤ (1 / 16 : ℝ) * T.fastRadius := by simpa using hfc
    let η₁ : ℝ := min T.parameterRadius (T.stateRadius / 8)
    have hη₁ : 0 < η₁ := lt_min T.parameterRadius_positive
      (div_pos T.stateRadius_positive (by norm_num))
    have hρρ : ρ ≤ T.profileRadius / 2 := by
      nlinarith [hρsmall, T.profileRadius_positive]
    have hoη : o ≤ η₁ / 2 := by
      by_cases hp : T.parameterRadius ≤ T.stateRadius / 8
      · have hηeq : η₁ = T.parameterRadius := by simp [η₁, min_eq_left hp]
        rw [hηeq]
        have hmin := min_le_left T.parameterRadius T.stateRadius
        nlinarith [hosmall, hmin]
      · have hs : T.stateRadius / 8 ≤ T.parameterRadius := le_of_not_ge hp
        have hηeq : η₁ = T.stateRadius / 8 := by simp [η₁, min_eq_right hs]
        rw [hηeq]
        have hmin := min_le_right T.parameterRadius T.stateRadius
        nlinarith [hosmall, hmin]
    obtain ⟨κ, M₁, hκ, hM₁, hM₁sum, hfar⟩ :=
      residual_entry_far_anchors T kind r d
    obtain ⟨C, hC, heng⟩ := residual_anchored_jets T.geometry S.slow
      (additiveBSlowCenter S) (ρ₁ := T.profileRadius) (η₁ := η₁)
      T.profileRadius_positive hη₁ hρ hρρ ho hoη κ hκ D
    let W : ℝ := Hilbert16.AdditiveA.profileWeightSum S.slow
    let WD : ℝ := W * D
    let δ : ℝ := min (T.profileRadius / 2) (η₁ / 2)
    let X : ℝ := (max 1 ((D : ℝ) / δ)) ^ D
    let O : ℝ := (2 / T.geometry.obstacle) ^ WD
    let C₀ : ℝ := (d.factorial : ℝ) * (8 / T.stateRadius) ^ d
    let α : ℝ := C₀ * X * 16 ^ WD * O
    let β : ℝ := C * O
    have hW : 0 ≤ W := by
      dsimp [W, Hilbert16.AdditiveA.profileWeightSum]
      exact Finset.sum_nonneg fun i _ => abs_nonneg _
    have hWDSum : 0 ≤ WD := by dsimp [WD]; positivity
    have hδ : 0 < δ := by
      dsimp [δ]
      exact lt_min (div_pos T.profileRadius_positive (by norm_num))
        (div_pos hη₁ (by norm_num))
    have hX : 0 < X := by
      dsimp [X]
      exact pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
    have hO : 0 < O := by
      dsimp [O]
      exact Real.rpow_pos_of_pos (div_pos (by norm_num) T.geometry.obstacle_positive) _
    have hC₀ : 0 ≤ C₀ := by
      dsimp [C₀]
      positivity [T.stateRadius_positive]
    have hα : 0 ≤ α := by dsimp [α]; positivity
    have hβ : 0 ≤ β := by dsimp [β]; positivity
    let Maj : (Fin r.dimension → ℕ) → ℝ := fun ν =>
      T.majorant (residualLeftPart (r.index ν)) (residualRightPart (r.index ν))
    let M : (Fin r.dimension → ℕ) → ℝ := fun ν => α * Maj ν + β * M₁ ν
    have hMaj : ∀ ν, 0 ≤ Maj ν := fun ν => T.majorant_nonnegative _ _
    have hM : ∀ ν, 0 ≤ M ν := by
      intro ν
      dsimp [M]
      exact add_nonneg (mul_nonneg hα (hMaj ν)) (mul_nonneg hβ (hM₁ ν))
    have hfast : f ≤ T.fastRadius := by
      nlinarith [hfsmall, T.fastRadius_positive]
    have hfastHalf : f ≤ T.fastRadius / 2 := by
      nlinarith [hfsmall, T.fastRadius_positive]
    have hMajAtFast := residualSlowMajorant_summable T r
    have hMajAtF : Summable (fun ν => Maj ν * f ^ additiveFastDegree ν) := by
      apply Summable.of_nonneg_of_le
      · intro ν
        exact mul_nonneg (hMaj ν) (pow_nonneg hf.le _)
      · intro ν
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hf.le hfast _) (hMaj ν)
      · simpa [Maj] using hMajAtFast
    have hM₁AtF : Summable (fun ν => M₁ ν * f ^ additiveFastDegree ν) := by
      apply Summable.of_nonneg_of_le
      · intro ν
        exact mul_nonneg (hM₁ ν) (pow_nonneg hf.le _)
      · intro ν
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hf.le hfastHalf _) (hM₁ ν)
      · exact hM₁sum
    have hMsum : Summable (fun ν => M ν * f ^ additiveFastDegree ν) := by
      have hsum := (hMajAtF.mul_left α).add (hM₁AtF.mul_left β)
      apply hsum.congr
      intro ν
      dsimp [M]
      ring
    let K : ℝ := 1 + ∑' ν, M ν * f ^ additiveFastDegree ν
    have htsum : 0 ≤ ∑' ν, M ν * f ^ additiveFastDegree ν :=
      tsum_nonneg fun ν => mul_nonneg (hM ν) (pow_nonneg hf.le _)
    have hK : 0 < K := by dsimp [K]; linarith
    refine ⟨K, M, hK, hM, hMsum, ?_, ?_⟩
    · dsimp [K]
      linarith
    · intro upper q R qArg w z word ν hq hR hD hwork
      let e : AdditiveBSlowEntry S := ⟨kind, r.index ν, d⟩
      let E : Bool → ℝ → ℝ → ℂ → ℂ →
          ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension)) → ℂ :=
        fun upper q R qArg w a =>
          T.entry e upper q R (additiveBSlowPoint S qArg w a)
      let g : Bool → ℝ → ℝ → ℂ → ℂ →
          ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension)) → ℂ :=
        fun _ _ _ _ _ _ => 0
      let mx : ℝ := max ‖w‖ q
      let Rt : ℝ := min R (16 * mx)
      let wt : ℝ := (Hilbert16.Blueprint.Elimination.radialJetWeight S.slow word : ℝ)
      have hq1 : 1 < q := lt_trans T.geometry.threshold_large hq
      have hq0 : 0 < q := by linarith
      have hmxq : q ≤ mx := by dsimp [mx]; exact le_max_right _ _
      have hmxw : ‖w‖ ≤ mx := by dsimp [mx]; exact le_max_left _ _
      have hhwpoly := residual_working_polygon T ρ o upper q R qArg w z hq hR hwork
      have hRtR : Rt ≤ R := by dsimp [Rt]; exact min_le_left _ _
      have hRt4 : 4 * q < Rt := by
        dsimp [Rt]
        apply lt_min hR
        nlinarith [hmxq, hq0]
      have hRt1 : 1 ≤ Rt := by nlinarith [hq1, hRt4]
      have hsmallRt : Rt = R ∨ 2 * ‖w‖ ≤ Rt := by
        rcases le_total R (16 * mx) with h | h
        · left
          dsimp [Rt]
          exact min_eq_left h
        · right
          dsimp [Rt]
          rw [min_eq_right h]
          nlinarith [hmxw, norm_nonneg w]
      obtain ⟨hqArgRt, hwRt, hballRt⟩ :=
        Hilbert16.AdditiveA.anchor_change_geometry T.geometry hq1 hRt4 hRtR
          hwork.1.1 hhwpoly hwork.2.2 hsmallRt
      have hwt := Hilbert16.AdditiveA.radialJetWeight_bounds S.slow word
      have hWD : wt ≤ W * D := by
        dsimp [wt, WD]
        exact hwt.2.trans
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hD) hW)
      have hwt0 : 0 ≤ wt := hwt.1
      have ho1 : T.geometry.obstacle ≤ 1 := by
        nlinarith [T.geometry.obstacle_small, T.geometry.tilt_small]
      have hwlow : T.geometry.obstacle * q / 2 ≤ ‖w‖ := by
        have hlast := hhwpoly.2.2.2
        have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
        have hside : (if upper then w.im else -w.im) ≤ ‖w‖ := by
          have him := Complex.abs_im_le_norm w
          cases upper with
          | false =>
              have hneg : -w.im ≤ |w.im| := by
                simpa [abs_neg] using (le_abs_self (-w.im))
              exact hneg.trans him
          | true => exact (le_abs_self w.im).trans him
        have htilt : T.geometry.tilt * |w.re| ≤ (1 / 8) * ‖w‖ := by
          calc
            T.geometry.tilt * |w.re| ≤ T.geometry.tilt * ‖w‖ :=
              mul_le_mul_of_nonneg_left hre T.geometry.tilt_positive.le
            _ ≤ (1 / 8) * ‖w‖ :=
              mul_le_mul_of_nonneg_right (by linarith [T.geometry.tilt_small])
                (norm_nonneg w)
        have hobs : T.geometry.obstacle * q < 2 * ‖w‖ := by
          have hsum : T.geometry.obstacle * q <
              (if upper then w.im else -w.im) + T.geometry.tilt * |w.re| := by linarith
          calc
            T.geometry.obstacle * q <
                (if upper then w.im else -w.im) + T.geometry.tilt * |w.re| := hsum
            _ ≤ ‖w‖ + (1 / 8) * ‖w‖ := add_le_add hside htilt
            _ ≤ 2 * ‖w‖ := by nlinarith [norm_nonneg w]
        nlinarith
      obtain ⟨hwa1, hwa2⟩ := residual_weight_absorb T.geometry.obstacle_positive
        ho1 hq1.le hwlow hwt0 hWD
      let Cν : ℝ := C₀ * Maj ν
      let Bc : ℝ := Cν
      have hBc : 0 ≤ Bc := by dsimp [Bc, Cν]; exact mul_nonneg hC₀ (hMaj ν)
      have hKn : 0 ≤ M₁ ν := hM₁ ν
      have hE : ∀ R₁ : ℝ, 4 * q < R₁ → R₁ ≤ R →
          qArg ∈ T.geometry.innerRoom upper q R₁ →
          w ∈ additivePolygon T.geometry.factor T.geometry.slope
            T.geometry.obstacle T.geometry.tilt q R₁ upper →
          AnalyticOnNhd ℂ (E upper q R₁ qArg w)
              (radialProfileBox S.slow (additiveBSlowCenter S) T.profileRadius η₁ R₁) ∧
            AnalyticOnNhd ℂ (g upper q R₁ qArg w)
              (radialProfileBox S.slow (additiveBSlowCenter S) T.profileRadius η₁ R₁) := by
        intro R₁ hR₁ hR₁R hz₁ hw₁
        constructor
        · intro a ha
          have hdomain := residualSlowPoint_mem_domain T upper q R₁ hq hR₁
            qArg w hz₁ hw₁ a ha
          have hentry := residual_entry_analytic T e upper q R₁ hq hR₁
            (additiveBSlowPoint S qArg w a) hdomain
          have hmap := (analyticOnNhd_additiveBSlowPoint_lateral S qArg w) a
            (Set.mem_univ a)
          exact hentry.comp hmap
        · intro a ha
          exact analyticAt_const
      have hgAnchor : ∀ R₁ R₂ : ℝ, 4 * q < R₁ → R₁ ≤ R₂ → R₂ ≤ R →
          qArg ∈ additivePolygon T.geometry.factor T.geometry.slope
            T.geometry.obstacle T.geometry.tilt q R₁ upper →
          w ∈ additivePolygon T.geometry.factor T.geometry.slope
            T.geometry.obstacle T.geometry.tilt q R₁ upper →
          ∀ a, g upper q R₂ qArg w a = g upper q R₁ qArg w a := by
        intro R₁ R₂ hR₁ hR₁₂ hR₂ hz₁ hw₁ a
        rfl
      have hcore : ∀ a ∈ radialProfileBox S.slow (additiveBSlowCenter S)
          T.profileRadius η₁ Rt,
          ‖E upper q Rt qArg w a - g upper q Rt qArg w a‖ ≤ Bc := by
        intro a ha
        let x : AdditiveBPoint S := additiveBSlowPoint S qArg w a
        have hxDomain := residualSlowPoint_mem_domain T upper q Rt hq hRt4
          qArg w hqArgRt hwRt a ha
        change x ∈ additiveBParameterDomain T.geometry S T.profileRadius
          T.parameterRadius T.stateRadius upper q Rt at hxDomain
        have hxParts : x.1.1 ∈ T.geometry.innerRoom upper q Rt ∧
            x.1.2.1 ∈ T.geometry.domain upper q Rt ∧
            x.1.2.2 ∈ radialProfileBox S.slow (complexify S.parameterCenter)
              T.profileRadius T.parameterRadius Rt := by
          exact ⟨hxDomain.1, hxDomain.2.1, hxDomain.2.2.1⟩
        have hstateOffset : ‖x.2 - (S.stateCenter : ℂ)‖ < T.stateRadius / 8 := by
          have hle := residualSlowPoint_state_norm_le S a
          have haOrd : ‖(fun i : Fin (1 + S.ordinaryDimension) =>
              a (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ < η₁ := by
            change _ ∧ _ < _ at ha
            exact ha.2
          have hle' : ‖x.2 - (S.stateCenter : ℂ)‖ ≤
              ‖(fun i : Fin (1 + S.ordinaryDimension) =>
                a (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ := by
            simpa [x, additiveBSlowPoint] using hle
          exact hle'.trans_lt (lt_of_lt_of_le haOrd (min_le_right _ _))
        let ψ : ℂ → ℂ := fun u => if kind then
          T.transformCoefficient upper q Rt (r.index ν) (x.1, u) else
          T.driftCoefficient upper q Rt (r.index ν) (x.1, u)
        let μ := r.index ν
        have hδpos : 0 < T.stateRadius / 8 := by positivity [T.stateRadius_positive]
        have hcenterLarge : ∀ u ∈ Metric.ball x.2 (2 * (T.stateRadius / 8)),
            ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by
          intro u hu
          have hux : ‖u - x.2‖ < 2 * (T.stateRadius / 8) := by
            simpa [dist_eq_norm] using Metric.mem_ball.mp hu
          have htriangle : ‖u - (S.stateCenter : ℂ)‖ ≤
              ‖u - x.2‖ + ‖x.2 - (S.stateCenter : ℂ)‖ := by
            have heq : u - (S.stateCenter : ℂ) =
                (u - x.2) + (x.2 - (S.stateCenter : ℂ)) := by abel
            rw [heq]
            exact norm_add_le _ _
          calc
            ‖u - (S.stateCenter : ℂ)‖ ≤
                ‖u - x.2‖ + ‖x.2 - (S.stateCenter : ℂ)‖ := htriangle
            _ < 2 * (T.stateRadius / 8) + T.stateRadius / 8 :=
                add_lt_add hux hstateOffset
            _ < T.stateRadius := by nlinarith [T.stateRadius_positive]
        have hclosedLarge : Metric.closedBall x.2 (T.stateRadius / 8) ⊆
            Metric.ball x.2 (2 * (T.stateRadius / 8)) := by
          intro u hu
          apply Metric.mem_ball.mpr
          have hdist : dist u x.2 ≤ T.stateRadius / 8 := Metric.mem_closedBall.mp hu
          exact lt_of_le_of_lt hdist (by nlinarith [T.stateRadius_positive])
        have hdomainState : ∀ u, ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius →
            (x.1, u) ∈ additiveBParameterDomain T.geometry S T.profileRadius
              T.parameterRadius T.stateRadius upper q Rt := by
          intro u hu
          exact ⟨hxParts.1, hxParts.2.1, hxParts.2.2, hu⟩
        have hcoeffAnalytic : AnalyticOnNhd ℂ
            (fun y : AdditiveBPoint S => if kind then
              T.transformCoefficient upper q Rt μ y else T.driftCoefficient upper q Rt μ y)
            (additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
              T.stateRadius upper q Rt) := by
          cases kind with
          | false => simpa using T.drift_analytic upper q Rt μ hq hRt4
          | true => simpa using T.transform_analytic upper q Rt μ hq hRt4
        have hψanalytic : AnalyticOnNhd ℂ ψ
            (Metric.ball x.2 (2 * (T.stateRadius / 8))) := by
          intro u hu
          have hdom := hdomainState u (hcenterLarge u hu)
          have hline : AnalyticAt ℂ (fun v : ℂ => (x.1, v)) u :=
            analyticAt_const.prod analyticAt_id
          exact (hcoeffAnalytic (x.1, u) hdom).comp hline
        have hψbound : ∀ u ∈ Metric.closedBall x.2 (T.stateRadius / 8),
            ‖ψ u‖ ≤ Maj ν := by
          intro u hu
          have huState : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by
            have huLarge := hclosedLarge hu
            have hdist : ‖u - x.2‖ < 2 * (T.stateRadius / 8) := by
              have hdist' := Metric.mem_ball.mp huLarge
              simpa [dist_eq_norm] using hdist'
            have htriangle : ‖u - (S.stateCenter : ℂ)‖ ≤
                ‖u - x.2‖ + ‖x.2 - (S.stateCenter : ℂ)‖ := by
              have heq : u - (S.stateCenter : ℂ) =
                  (u - x.2) + (x.2 - (S.stateCenter : ℂ)) := by abel
              rw [heq]
              exact norm_add_le _ _
            nlinarith [T.stateRadius_positive]
          have hdom := hdomainState u huState
          have hmaj := T.majorizes upper q Rt
            (residualLeftPart μ) (residualRightPart μ) (x.1, u) hq hRt4 hdom
          have hμ := residual_index_append_parts μ
          rw [hμ] at hmaj
          have hselected : ‖ψ u‖ ≤ Maj ν := by
            dsimp [ψ, Maj, μ]
            cases kind with
            | false =>
                exact (le_add_of_nonneg_left (norm_nonneg _)).trans hmaj
            | true =>
                exact (le_add_of_nonneg_right (norm_nonneg _)).trans hmaj
          exact hselected
        have hdc : DiffContOnCl ℂ ψ (Metric.ball x.2 (T.stateRadius / 8)) :=
          hψanalytic.differentiableOn.diffContOnCl_ball hclosedLarge
        have hCauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le d
          hδpos hdc (fun u hu => hψbound u (sphere_subset_closedBall hu))
        have hformula : (d.factorial : ℝ) * Maj ν / (T.stateRadius / 8) ^ d =
            C₀ * Maj ν := by
          dsimp [C₀]
          have hratio : ((T.stateRadius / 8) ^ d)⁻¹ = (8 / T.stateRadius) ^ d := by
            calc
              ((T.stateRadius / 8) ^ d)⁻¹ =
                  (T.stateRadius ^ d / 8 ^ d)⁻¹ := by rw [div_pow]
              _ = 8 ^ d / T.stateRadius ^ d := inv_div _ _
              _ = (8 / T.stateRadius) ^ d := by rw [div_pow]
          calc
            (d.factorial : ℝ) * Maj ν / (T.stateRadius / 8) ^ d =
                (d.factorial : ℝ) * Maj ν * ((T.stateRadius / 8) ^ d)⁻¹ := by
                  rw [div_eq_mul_inv]
            _ = (d.factorial : ℝ) * (8 / T.stateRadius) ^ d * Maj ν := by
                  rw [hratio]
                  ring
        have hentry : T.entry e upper q Rt x = iteratedDeriv d ψ x.2 := by
          simp [AdditiveBResidualTransformation.entry, e, ψ, μ, x]
        have hbound : ‖T.entry e upper q Rt x‖ ≤ C₀ * Maj ν := by
          rw [hentry]
          calc
            ‖iteratedDeriv d ψ x.2‖ ≤
                (d.factorial : ℝ) * Maj ν / (T.stateRadius / 8) ^ d := hCauchy
            _ = C₀ * Maj ν := hformula
        simpa [E, g, x, Bc, Cν] using hbound
      have hneigh : ∀ R₁ R₂ : ℝ, 4 * q < R₁ → 16 * mx ≤ R₁ →
          R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
          qArg ∈ T.geometry.innerRoom upper q R₁ →
          w ∈ additivePolygon T.geometry.factor T.geometry.slope
            T.geometry.obstacle T.geometry.tilt q R₁ upper →
          ∀ a, a ∈ radialProfileBox S.slow (additiveBSlowCenter S)
            T.profileRadius η₁ R₂ →
            ‖E upper q R₂ qArg w a - E upper q R₁ qArg w a‖ ≤
              M₁ ν * Real.exp (-κ * R₁) := by
        intro R₁ R₂ hR₁ hA hR₁₂ hR₂ hz₁ hw₁ a ha
        simpa [E, mul_neg] using
          (hfar upper q R₁ R₂ hq hR₁ hR₁₂ qArg w hA hz₁ hw₁ a ha ν)
      have hjet := heng E g upper q R qArg w z 16 Bc (M₁ ν) word
        hq hR hwork.1.1 hhwpoly hwork.2.2 hwork.2.1 hD
        (by norm_num) hBc hKn hE hgAnchor hcore hneigh
      have hwa : 0 < T.geometry.obstacle := T.geometry.obstacle_positive
      have hmx0 : 0 ≤ mx := le_trans (le_of_lt hq0) hmxq
      have hAwt : (16 * mx) ^ wt ≤
          16 ^ (W * D) * (O * ‖w‖ ^ wt) := by
        have hweight : mx ^ wt ≤ O * ‖w‖ ^ wt := by
          simpa [mx, O] using hwa1
        calc
          (16 * mx) ^ wt = 16 ^ wt * mx ^ wt :=
            Real.mul_rpow (by norm_num) hmx0
          _ ≤ 16 ^ (W * D) * mx ^ wt :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hWD)
              (Real.rpow_nonneg hmx0 wt)
          _ ≤ 16 ^ (W * D) * (O * ‖w‖ ^ wt) :=
            mul_le_mul_of_nonneg_left hweight
              (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 16) (W * D))
      have hexp : Real.exp (-(κ / 2) * (16 * mx)) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have hnonneg : 0 ≤ (κ / 2) * (16 * mx) := by positivity
        nlinarith
      have hcoreTerm : Bc * X * (16 * mx) ^ wt ≤
          α * Maj ν * ‖w‖ ^ wt := by
        calc
          Bc * X * (16 * mx) ^ wt ≤
              Bc * X * (16 ^ (W * D) * (O * ‖w‖ ^ wt)) :=
                mul_le_mul_of_nonneg_left hAwt (by positivity)
          _ = α * Maj ν * ‖w‖ ^ wt := by
                dsimp [Bc, Cν, α, C₀, X, O, Maj]
                ring
      have hchainTerm : C * M₁ ν * Real.exp (-(κ / 2) * (16 * mx)) ≤
          β * M₁ ν * ‖w‖ ^ wt := by
        calc
          C * M₁ ν * Real.exp (-(κ / 2) * (16 * mx)) ≤ C * M₁ ν * 1 :=
            mul_le_mul_of_nonneg_left hexp (mul_nonneg hC.le (hM₁ ν))
          _ = C * M₁ ν := by ring
          _ = C * M₁ ν * 1 := by ring
          _ ≤ C * M₁ ν * (O * ‖w‖ ^ wt) := by
            simpa [O] using mul_le_mul_of_nonneg_left hwa2 (mul_nonneg hC.le (hM₁ ν))
          _ = β * M₁ ν * ‖w‖ ^ wt := by dsimp [β, O]; ring
      calc
        ‖complexProfileJet word (fun a =>
            T.entry ⟨kind, r.index ν, d⟩ upper q R
              (additiveBSlowPoint S qArg w a)) z‖ ≤
            Bc * X * (16 * mx) ^ wt +
              C * M₁ ν * Real.exp (-(κ / 2) * (16 * mx)) := by
                simpa [E, g, Bc, X, wt, mx] using hjet
        _ ≤ α * Maj ν * ‖w‖ ^ wt + β * M₁ ν * ‖w‖ ^ wt :=
              add_le_add hcoreTerm hchainTerm
        _ = M ν * Real.rpow ‖w‖ wt := by
              dsimp [M, Maj]
              ring
        _ = M ν * Real.rpow ‖w‖
              (Hilbert16.Blueprint.Elimination.radialJetWeight S.slow word : ℝ) := rfl

end Hilbert16.AdditiveB
