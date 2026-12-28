import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.Pending.AnchorGeometry
import Hilbert16.AdditiveA.Pending.GevreyAbsorb
import Hilbert16.AdditiveA.Pending.JetWeightBound
import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.AdditiveB.FormalParts
import Hilbert16.AdditiveB.Pending.AnchoredJets
import Hilbert16.AdditiveB.Pending.CoreGevrey
import Hilbert16.AdditiveB.Pending.FarAnchors
import Hilbert16.AdditiveB.Pending.PartialAnalytic
import Hilbert16.AdditiveB.Pending.PartialAnchor
import Hilbert16.AdditiveB.Pending.ResidualEntryAnalytic
import Hilbert16.Blueprint.Controls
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
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPartial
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
/-! # Weighted Gevrey remainders of the actual residual entries -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Metric
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch (pattern of `Hilbert16.AdditiveA.lateral_remainder_engine`, AdditiveA/LateralJets.lean:56).
Take `c_F` from the hypothesis `hformal` (the statement of `exists_residual_formal_series`) and
`c D := c_F D / 16`. Fix `T ρ o f` and let `F` be
the formal series of radii `c_F min 1 S.profileRadius`, `c_F min S.parameterRadius S.stateRadius`,
`c_F S.profileRadius` (so `hF`, and `8 F.profileRadius ≤ min S.profileRadius (1/2)`,
`8 F.ordinaryRadius ≤ min S.parameterRadius S.stateRadius` since `c_F ≤ 1/16`; `f ≤ min T.fastRadius F.fastRadius / 2` since `T.fastRadius < S.profileRadius / 4`).
Amplitude radii `ρa := c_F T.profileRadius` (`ρa min S.profileRadius (1/4) < 2 F.profileRadius
T.profileRadius`), `ηa := c_F min T.parameterRadius T.stateRadius`; engine box `ρ₁ := ρa`,
`η₁ := min ηa (min T.stateRadius F.ordinaryRadius / 8)` (`ρ ≤ ρ₁ / 2`, `o ≤ η₁ / 2`), `A := 16`.
Fix `kind r d D`: `K₁ cc β` from `residual_core_gevrey`, `c₁ M₁` from `residual_entry_far_anchors`,
`C` from `residual_anchored_jets` (`κ := c₁`), `c_a K_a` from
`Hilbert16.AdditiveA.exp_le_gevrey_of_le (b := 8 c₁)`.
For `J ≥ 1`: `E := T.entry ⟨kind, r.index ν, d⟩ ∘ additiveBSlowPoint S z w`,
`g := additiveBSlowPartial T (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩ J ∘ …`: analyticity of `E`
(`residual_entry_analytic`) and `g` (`additiveBSlowPartial_analytic`), anchor independence of `g`
(`additiveBSlowPartial_anchor`), core bound at `Rt := min R (16 max ‖w‖ q)` from `residual_core_gevrey`
(`anchor_change_geometry`: `w` is a padded point of `Rt`) with `Bc := β ν K₁^(J+1) J! ‖w‖^(-J)` for
`J ≤ cc ‖w‖`, neighbours `Kn := M₁ ν`. Convert as in `residual_lateral_bounds`, and
`exp (-(c₁ / 2) 16 max ‖w‖ q) ≤ exp (-(8 c₁) ‖w‖) ≤ K_a^(J+1) J! ‖w‖^(-J)` for `J ≤ c_a ‖w‖`.
So `M J ν := (β ν Cauchy_D + C M₁ ν) (32 / obstacle)^(W D) K₂^(J+1) J!` with `K₂ := max K₁ K_a`,
`c' := min cc c_a`, and `Σ_ν M J ν f^|ν| ≤ Σ₀ K₂^(J+1) J! ≤ K^(J+1) J!` for `K := K₂ max 1 Σ₀`. -/

private lemma analyticOnNhd_additiveBSlowPoint_private (S : AdditiveBSpec) (q w : ℂ) :
    AnalyticOnNhd ℂ (fun z : AdditiveBSlowArguments S => additiveBSlowPoint S q w z) Set.univ := by
  have h_coord (j : Fin (S.slow.count + 1 + S.ordinaryDimension)) :
      AnalyticOnNhd ℂ (fun z : AdditiveBSlowArguments S =>
        Fin.append
          (fun i => z (Fin.castAdd (1 + S.ordinaryDimension) i))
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
      z (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension (0 : Fin 1)))) Set.univ :=
    (ContinuousLinearMap.proj (R := ℂ)
      (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension (0 : Fin 1))) :
      AdditiveBSlowArguments S →L[ℂ] ℂ).analyticOnNhd Set.univ
  exact h1.prod h2

private lemma additiveBSlowPoint_mem_parameterDomain_private {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) {upper : Bool} {q R : ℝ}
    {qArg w : ℂ} (hqArg : qArg ∈ T.geometry.innerRoom upper q R)
    (hw : w ∈ T.geometry.domain upper q R) {ρ η : ℝ}
    (hρ : ρ ≤ T.profileRadius) (hηp : η ≤ T.parameterRadius)
    (hηs : η ≤ T.stateRadius) {a : AdditiveBSlowArguments S}
    (ha : a ∈ radialProfileBox S.slow (additiveBSlowCenter S) ρ η R) :
    additiveBSlowPoint S qArg w a ∈ additiveBParameterDomain T.geometry S
      T.profileRadius T.parameterRadius T.stateRadius upper q R := by
  have hparam : ‖(fun i : Fin S.ordinaryDimension =>
      a (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i)) -
        complexify S.parameterCenter i)‖ ≤
      ‖(fun i : Fin (1 + S.ordinaryDimension) =>
        a (Fin.natAdd (S.slow.count + 1) i) - additiveBSlowCenter S i)‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    have hi := norm_le_pi_norm
      (fun j : Fin (1 + S.ordinaryDimension) =>
        a (Fin.natAdd (S.slow.count + 1) j) - additiveBSlowCenter S j)
      (Fin.natAdd 1 i)
    simpa [additiveBSlowCenter, Fin.append_right] using hi
  have hstate : ‖a (Fin.natAdd (S.slow.count + 1)
      (Fin.castAdd S.ordinaryDimension (0 : Fin 1))) - (S.stateCenter : ℂ)‖ ≤
      ‖(fun i : Fin (1 + S.ordinaryDimension) =>
        a (Fin.natAdd (S.slow.count + 1) i) - additiveBSlowCenter S i)‖ := by
    have hi := norm_le_pi_norm
      (fun j : Fin (1 + S.ordinaryDimension) =>
        a (Fin.natAdd (S.slow.count + 1) j) - additiveBSlowCenter S j)
      (Fin.castAdd S.ordinaryDimension (0 : Fin 1))
    simpa [additiveBSlowCenter, Fin.append_left] using hi
  have hprofileEq :
      (fun i : Fin (S.slow.count + 1) =>
        (additiveBSlowPoint S qArg w a).1.2.2 (Fin.castAdd S.ordinaryDimension i) *
          (if 0 < additiveSlowWeight S.slow i then
            (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)) =
      (fun i : Fin (S.slow.count + 1) =>
        a (Fin.castAdd (1 + S.ordinaryDimension) i) *
          (if 0 < additiveSlowWeight S.slow i then
            (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)) := by
    funext i
    simp [additiveBSlowPoint, Fin.append_left]
  have hparamEq :
      (fun i : Fin S.ordinaryDimension =>
        (additiveBSlowPoint S qArg w a).1.2.2 (Fin.natAdd (S.slow.count + 1) i) -
          complexify S.parameterCenter i) =
      (fun i : Fin S.ordinaryDimension =>
        a (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i)) -
          complexify S.parameterCenter i) := by
    funext i
    simp [additiveBSlowPoint, Fin.append_right]
  rcases ha with ⟨haProfile, haOrd⟩
  change (additiveBSlowPoint S qArg w a).1.1 ∈ T.geometry.innerRoom upper q R ∧
    (additiveBSlowPoint S qArg w a).1.2.1 ∈ T.geometry.domain upper q R ∧
    (additiveBSlowPoint S qArg w a).1.2.2 ∈
      radialProfileBox S.slow (complexify S.parameterCenter)
        T.profileRadius T.parameterRadius R ∧
    ‖(additiveBSlowPoint S qArg w a).2 - (S.stateCenter : ℂ)‖ < T.stateRadius
  refine ⟨hqArg, hw, ?_, ?_⟩
  · change ‖fun i : Fin (S.slow.count + 1) =>
        (additiveBSlowPoint S qArg w a).1.2.2 (Fin.castAdd S.ordinaryDimension i) *
          (if 0 < additiveSlowWeight S.slow i then
            (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ < T.profileRadius ∧
      ‖fun i : Fin S.ordinaryDimension =>
        (additiveBSlowPoint S qArg w a).1.2.2 (Fin.natAdd (S.slow.count + 1) i) -
          complexify S.parameterCenter i‖ < T.parameterRadius
    rw [hprofileEq]
    constructor
    · exact haProfile.trans_le hρ
    · rw [hparamEq]
      exact hparam.trans_lt (haOrd.trans_le hηp)
  · exact hstate.trans_lt (haOrd.trans_le hηs)

private lemma lateral_polygon_norm_lower_private (G : AdditiveLateralGeometry) (upper : Bool)
    {q R : ℝ} (hq : 1 < q) {w : ℂ}
    (hw : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) :
    G.obstacle * q / 2 ≤ ‖w‖ := by
  have hq0 : 0 < q := by linarith
  have hOq : 0 < G.obstacle * q := mul_pos G.obstacle_positive hq0
  have hw' : -G.factor * R < w.re ∧ w.re < G.factor * R ∧
      |w.im| < G.slope * (G.factor * R - |w.re|) ∧
      G.obstacle * q - G.tilt * |w.re| < (if upper then w.im else -w.im) := by
    simpa [additivePolygon] using hw
  by_cases hre : G.obstacle * q / 2 ≤ |w.re|
  · exact hre.trans (Complex.abs_re_le_norm w)
  · have hre' : |w.re| < G.obstacle * q / 2 := lt_of_not_ge hre
    have htilt1 : G.tilt < 1 := by linarith [G.tilt_small]
    have hprod : G.tilt * |w.re| < G.obstacle * q / 2 := by
      calc
        G.tilt * |w.re| ≤ 1 * |w.re| :=
          mul_le_mul_of_nonneg_right htilt1.le (abs_nonneg _)
        _ < 1 * (G.obstacle * q / 2) := mul_lt_mul_of_pos_left hre' (by norm_num)
        _ = G.obstacle * q / 2 := by ring
    have hside : G.obstacle * q / 2 < (if upper then w.im else -w.im) :=
      lt_trans (by nlinarith [hprod]) hw'.2.2.2
    have hsideIm : (if upper then w.im else -w.im) ≤ |w.im| := by
      cases upper with
      | false => exact neg_le_abs _
      | true => exact le_abs_self _
    exact (le_of_lt hside).trans (hsideIm.trans (Complex.abs_im_le_norm w))

private lemma lateral_weight_absorb_private {o q w wt WD : ℝ} (ho : 0 < o) (ho1 : o ≤ 1)
    (hq : 1 ≤ q) (hw : o * q / 2 ≤ w) (h0 : 0 ≤ wt) (h1 : wt ≤ WD) :
    (max w q) ^ wt ≤ (2 / o) ^ WD * w ^ wt ∧ 1 ≤ (2 / o) ^ WD * w ^ wt := by
  have hCpos : 0 < 2 / o := by positivity
  have hCge : 1 ≤ 2 / o := (le_div_iff₀ ho).2 (by linarith [ho1])
  have hWD : 0 ≤ WD := h0.trans h1
  have hOq : o ≤ o * q := by nlinarith [mul_le_mul_of_nonneg_left hq ho.le]
  have hhalf : o / 2 ≤ w := by nlinarith [hOq]
  have hwpos : 0 < w := (div_pos ho (by norm_num)).trans_le hhalf
  have hOqw : o * q ≤ 2 * w := by
    simpa [mul_comm] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).1 hw
  have hqle : q ≤ (2 / o) * w := by
    have hq' : q ≤ (2 * w) / o := (le_div_iff₀ ho).2 (by nlinarith [hOqw])
    calc q ≤ (2 * w) / o := hq'
      _ = (2 / o) * w := by field_simp [ne_of_gt ho]
  have hwl : w ≤ (2 / o) * w := by
    calc w = 1 * w := by ring
      _ ≤ (2 / o) * w := mul_le_mul_of_nonneg_right hCge hwpos.le
  have hmax : max w q ≤ (2 / o) * w := max_le hwl hqle
  constructor
  · calc
      (max w q) ^ wt ≤ ((2 / o) * w) ^ wt :=
        Real.rpow_le_rpow (le_trans hwpos.le (le_max_left _ _)) hmax h0
      _ = (2 / o) ^ wt * w ^ wt := Real.mul_rpow (le_of_lt hCpos) hwpos.le
      _ ≤ (2 / o) ^ WD * w ^ wt :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hCge h1)
          (Real.rpow_nonneg hwpos.le wt)
  · by_cases hw1 : 1 ≤ w
    · calc
        1 = 1 * 1 := by ring
        _ ≤ (2 / o) ^ WD * w ^ wt :=
          mul_le_mul (Real.one_le_rpow hCge hWD) (Real.one_le_rpow hw1 h0)
            (by norm_num) (by positivity)
    · have hwlt : w < 1 := lt_of_not_ge hw1
      have hRw : 1 ≤ (2 / o) * w := by
        calc
          1 = (2 / o) * (o / 2) := by field_simp [ne_of_gt ho]
          _ ≤ (2 / o) * w := mul_le_mul_of_nonneg_left hhalf (le_of_lt hCpos)
      have hwpow : w ^ WD ≤ w ^ wt := Real.rpow_le_rpow_of_exponent_ge hwpos hwlt.le h1
      have hprod : 1 ≤ (2 / o) ^ WD * w ^ WD := by
        calc
          1 ≤ ((2 / o) * w) ^ WD := Real.one_le_rpow hRw hWD
          _ = (2 / o) ^ WD * w ^ WD := Real.mul_rpow (le_of_lt hCpos) hwpos.le
      calc
        1 ≤ (2 / o) ^ WD * w ^ WD := hprod
        _ ≤ (2 / o) ^ WD * w ^ wt :=
          mul_le_mul_of_nonneg_left hwpow (Real.rpow_nonneg (le_of_lt hCpos) WD)

set_option maxHeartbeats 8000000 in
/-- Weighted Gevrey remainders of every actual residual transformation's fixed-side entries
against the slow partial sums of the formal residual series, on rooms that are a fixed fraction of
its own, the fraction depending only on the room data, given the formal series on fractions of the
field's boxes. Source: `06-additive.tex:562–726`. -/
theorem residual_lateral_remainders_of_formal (hformal : ∃ c : AdditiveBRoomData → ℝ,
    (∀ D, 0 < c D ∧ c D ≤ 1 / 16) ∧
    ∀ (S : AdditiveBSpec) (ρ o f : ℝ), 0 < ρ → ρ ≤ c (additiveBRoomData S) * min 1 S.profileRadius →
      0 < o → o ≤ c (additiveBRoomData S) * min S.parameterRadius S.stateRadius →
      0 < f → f ≤ c (additiveBRoomData S) * S.profileRadius →
      ∃ F : ResidualFormalSeries S, F.profileRadius = ρ ∧ F.ordinaryRadius = o ∧
        F.fastRadius = f ∧ F.coefficient = residualFormalCoeffs S) :
    ∃ c : AdditiveBRoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (ρ o f : ℝ),
      0 < ρ → ρ ≤ c (additiveBRoomData S) * T.profileRadius →
      0 < o → o ≤ c (additiveBRoomData S) * min T.parameterRadius T.stateRadius →
      0 < f → f ≤ c (additiveBRoomData S) * T.fastRadius →
      ∀ kind (r : AdditiveBTailRequest S) d D, ∃ (K c' : ℝ) (M : ℕ → (Fin r.dimension → ℕ) → ℝ),
        0 < K ∧ 0 < c' ∧ (∀ J ν, 0 ≤ M J ν) ∧
        (∀ J, Summable (fun ν => M J ν * f ^ additiveFastDegree ν)) ∧
        (∀ J, (∑' ν, M J ν * f ^ additiveFastDegree ν) ≤ K ^ (J + 1) * (J.factorial : ℝ)) ∧
        ∀ upper q R qArg w z word (J : ℕ) ν,
        T.geometry.threshold < q → 4 * q < R → word.length ≤ D →
        1 ≤ J → (J : ℝ) ≤ c' * ‖w‖ →
        additiveBSlowWorkingPoint T ρ o upper q R qArg w z →
        ‖complexProfileJet word (fun a => T.entry ⟨kind, r.index ν, d⟩ upper q R
          (additiveBSlowPoint S qArg w a) - additiveBSlowPartial T (residualFormalCoeffs S)
            ⟨kind, r.index ν, d⟩ J upper q R (additiveBSlowPoint S qArg w a)) z‖ ≤
          M J ν * Real.rpow ‖w‖ ((radialJetWeight S.slow word : ℝ) - (J : ℝ)) := by
  classical
  obtain ⟨cF, hcF⟩ := hformal
  have hcFpos (S : AdditiveBSpec) : 0 < cF (additiveBRoomData S) :=
    (hcF.1 (additiveBRoomData S)).1
  have hcFle (S : AdditiveBSpec) : cF (additiveBRoomData S) ≤ 1 / 16 :=
    (hcF.1 (additiveBRoomData S)).2
  refine ⟨fun D => cF D / 16, fun D => div_pos (hcF.1 D).1 (by norm_num), ?_⟩
  intro S T ρ o f hρ hρc ho hoc hf hfc kind r d D
  let c₀ := cF (additiveBRoomData S)
  have hc₀ : 0 < c₀ := hcFpos S
  have hc₀le : c₀ ≤ 1 / 16 := hcFle S
  let ρF := c₀ * min 1 S.profileRadius
  let oF := c₀ * min S.parameterRadius S.stateRadius
  let fF := c₀ * T.fastRadius
  have hρF : 0 < ρF := mul_pos hc₀ (lt_min one_pos S.profileRadius_positive)
  have hoF : 0 < oF := mul_pos hc₀ (lt_min S.parameterRadius_positive S.stateRadius_positive)
  have hfF : 0 < fF := mul_pos hc₀ T.fastRadius_positive
  have hρFle : ρF ≤ c₀ * min 1 S.profileRadius := le_rfl
  have hoFle : oF ≤ c₀ * min S.parameterRadius S.stateRadius := le_rfl
  have hfFle : fF ≤ c₀ * S.profileRadius := by
    dsimp [fF]
    apply mul_le_mul_of_nonneg_left _ hc₀.le
    nlinarith [T.fastRadius_small, S.profileRadius_positive]
  obtain ⟨F, hFρeq, hFoEq, hFfeq, hFcoef⟩ :=
    hcF.2 S ρF oF fF hρF hρFle hoF hoFle hfF hfFle
  have hFρ : 8 * F.profileRadius ≤ min S.profileRadius (1 / 2) := by
    rw [hFρeq]
    apply le_min
    · have hmin : 0 ≤ min 1 S.profileRadius :=
        le_min (by norm_num) S.profileRadius_positive.le
      nlinarith [hc₀le, min_le_right 1 S.profileRadius]
    · have hmin : 0 ≤ min 1 S.profileRadius :=
        le_min (by norm_num) S.profileRadius_positive.le
      nlinarith [hc₀le, min_le_left 1 S.profileRadius]
  have hFo : 8 * F.ordinaryRadius ≤ min S.parameterRadius S.stateRadius := by
    rw [hFoEq]
    apply le_min
    · nlinarith [hc₀le, min_le_left S.parameterRadius S.stateRadius]
    · nlinarith [hc₀le, min_le_right S.parameterRadius S.stateRadius]
  let ρa := c₀ * T.profileRadius
  let ηa := c₀ * min T.parameterRadius T.stateRadius
  let η₁ := min ηa (min T.stateRadius F.ordinaryRadius / 8)
  have hρa : 0 < ρa := mul_pos hc₀ T.profileRadius_positive
  have hρaT : ρa ≤ T.profileRadius := by
    dsimp [ρa]
    exact mul_le_of_le_one_left T.profileRadius_positive.le (by linarith)
  have hρaF : ρa * min S.profileRadius (1 / 4) < 2 * F.profileRadius * T.profileRadius := by
    rw [hFρeq]
    have hscale : min S.profileRadius (1 / 4) < 2 * min 1 S.profileRadius := by
      by_cases hp : S.profileRadius ≤ 1
      · rw [min_eq_right hp]
        have hmin := min_le_left S.profileRadius (1 / 4)
        nlinarith [S.profileRadius_positive]
      · rw [min_eq_left (le_of_not_ge hp)]
        norm_num
    calc
      ρa * min S.profileRadius (1 / 4) <
          c₀ * T.profileRadius * (2 * min 1 S.profileRadius) := by
            dsimp [ρa]
            exact mul_lt_mul_of_pos_left hscale (mul_pos hc₀ T.profileRadius_positive)
      _ = 2 * (c₀ * min 1 S.profileRadius) * T.profileRadius := by ring
  have hηa : 0 < ηa := mul_pos hc₀ (lt_min T.parameterRadius_positive T.stateRadius_positive)
  have hηaT : ηa ≤ min T.parameterRadius T.stateRadius := by
    dsimp [ηa]
    exact mul_le_of_le_one_left (lt_min T.parameterRadius_positive T.stateRadius_positive).le
      (by linarith)
  have hTstateS : T.stateRadius ≤ S.stateRadius := by
    nlinarith [T.stateRadius_small, S.stateRadius_positive]
  have hTmin_le : min T.parameterRadius T.stateRadius ≤ min S.parameterRadius S.stateRadius :=
    min_le_min T.parameterRadius_small.le hTstateS
  have hηaF : ηa ≤ F.ordinaryRadius := by
    rw [hFoEq]
    dsimp [ηa]
    exact mul_le_mul_of_nonneg_left hTmin_le hc₀.le
  have hη₁ : 0 < η₁ := lt_min hηa (by positivity [T.stateRadius_positive, F.ordinaryRadius_positive])
  have hρρ : ρ ≤ ρa / 2 := by
    have hρc' : ρ ≤ (c₀ / 16) * T.profileRadius := by simpa [c₀] using hρc
    dsimp [ρa]
    nlinarith [hc₀, T.profileRadius_positive]
  have hηη : o ≤ η₁ / 2 := by
    have ho' : o ≤ (c₀ / 16) * min T.parameterRadius T.stateRadius := by
      simpa [c₀] using hoc
    have hηa' : 2 * o ≤ ηa := by dsimp [ηa]; nlinarith
    have hηstate : c₀ * min T.parameterRadius T.stateRadius ≤ T.stateRadius := by
      calc
        c₀ * min T.parameterRadius T.stateRadius ≤ min T.parameterRadius T.stateRadius :=
          mul_le_of_le_one_left (lt_min T.parameterRadius_positive T.stateRadius_positive).le
            (by linarith)
        _ ≤ T.stateRadius := min_le_right _ _
    have hηformal : c₀ * min T.parameterRadius T.stateRadius ≤ F.ordinaryRadius := by
      rw [hFoEq]
      exact mul_le_mul_of_nonneg_left hTmin_le hc₀.le
    have hηboth : c₀ * min T.parameterRadius T.stateRadius ≤
        min T.stateRadius F.ordinaryRadius := le_min hηstate hηformal
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    dsimp [η₁]
    exact le_min (by nlinarith [hηa']) (by nlinarith [hηboth])
  have hηaTparam : ηa ≤ T.parameterRadius := hηaT.trans (min_le_left _ _)
  obtain ⟨K₁, cc, β, hK₁, hcc, hβ, hβsum, hcore⟩ :=
    residual_core_gevrey T F hFcoef hFρ hFo kind r d hρa hρaT hρaF hηa hηaTparam hηaF
  obtain ⟨c₁, M₁, hc₁, hM₁, hM₁sum, hfar⟩ := residual_entry_far_anchors T kind r d
  obtain ⟨C, hC, hanchored⟩ := residual_anchored_jets T.geometry S.slow
    (additiveBSlowCenter S) hρa hη₁ hρ hρρ ho hηη c₁ hc₁ D
  obtain ⟨ca, Ka, hca, hKa, habs⟩ :=
    Hilbert16.AdditiveA.exp_le_gevrey_of_le (b := 8 * c₁) (by positivity)
  let K₀ := max K₁ Ka
  let c' := min cc ca
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  have hc' : 0 < c' := lt_min hcc hca
  have hfTc : f ≤ (c₀ / 16) * T.fastRadius := by
    simpa [c₀] using hfc
  have hfT : f ≤ T.fastRadius / 2 := by
    have hcsmall : c₀ / 16 ≤ 1 / 2 := by nlinarith [hc₀le]
    calc
      f ≤ (c₀ / 16) * T.fastRadius := hfTc
      _ ≤ T.fastRadius / 2 := by
        calc
          (c₀ / 16) * T.fastRadius ≤ (1 / 2) * T.fastRadius :=
            mul_le_mul_of_nonneg_right hcsmall T.fastRadius_positive.le
          _ = T.fastRadius / 2 := by ring
  have hfFhalf : f ≤ F.fastRadius / 2 := by
    rw [hFfeq]
    calc
      f ≤ (c₀ / 16) * T.fastRadius := hfTc
      _ ≤ (c₀ * T.fastRadius) / 2 := by
        calc
          (c₀ / 16) * T.fastRadius ≤ (c₀ / 2) * T.fastRadius := by
            exact mul_le_mul_of_nonneg_right (by nlinarith [hc₀]) T.fastRadius_positive.le
          _ = (c₀ * T.fastRadius) / 2 := by ring
  have hfbase : f ≤ min T.fastRadius F.fastRadius / 2 := by
    rcases le_total T.fastRadius F.fastRadius with hTF | hFT
    · rw [min_eq_left hTF]
      exact hfT
    · rw [min_eq_right hFT]
      exact hfFhalf
  have hβsumf : Summable (fun ν => β ν * f ^ additiveFastDegree ν) := by
    refine Summable.of_nonneg_of_le
      (fun ν => mul_nonneg (hβ ν) (pow_nonneg hf.le _)) (fun ν => ?_) hβsum
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hf.le hfbase _) (hβ ν)
  have hM₁sumf : Summable (fun ν => M₁ ν * f ^ additiveFastDegree ν) := by
    refine Summable.of_nonneg_of_le
      (fun ν => mul_nonneg (hM₁ ν) (pow_nonneg hf.le _)) (fun ν => ?_) hM₁sum
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hf.le hfT _) (hM₁ ν)
  let W := Hilbert16.AdditiveA.profileWeightSum S.slow
  let wd := W * D
  let m₂ := min (ρa / 2) (η₁ / 2)
  let X := (max 1 (D / m₂)) ^ D
  let P := (2 / T.geometry.obstacle) ^ wd
  let Lβ := X * 16 ^ wd * P
  let Lm := C * P
  let L := Lβ * (∑' ν, β ν * f ^ additiveFastDegree ν) +
      Lm * (∑' ν, M₁ ν * f ^ additiveFastDegree ν)
  let K := K₀ * max 1 L
  let M : ℕ → (Fin r.dimension → ℕ) → ℝ := fun J ν =>
    (Lβ * β ν + Lm * M₁ ν) * (K₀ ^ (J + 1) * (J.factorial : ℝ))
  have hm₂ : 0 < m₂ := by dsimp [m₂]; positivity
  have hW : 0 ≤ W := by
    dsimp [W, Hilbert16.AdditiveA.profileWeightSum]
    exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hwd : 0 ≤ wd := mul_nonneg hW (Nat.cast_nonneg D)
  have hLβ : 0 < Lβ := by
    dsimp [Lβ, X, P]
    have hX : 0 < (max 1 (D / m₂)) ^ D :=
      pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) D
    have h16 : 0 < (16 : ℝ) ^ wd := Real.rpow_pos_of_pos (by norm_num) wd
    have hP : 0 < (2 / T.geometry.obstacle) ^ wd :=
      Real.rpow_pos_of_pos (div_pos (by norm_num) T.geometry.obstacle_positive) wd
    positivity
  have hLm : 0 < Lm := by
    dsimp [Lm, P]
    exact mul_pos hC
      (Real.rpow_pos_of_pos (div_pos (by norm_num) T.geometry.obstacle_positive) wd)
  have hL : 0 ≤ L := by
    dsimp [L]
    have hβts : 0 ≤ ∑' ν, β ν * f ^ additiveFastDegree ν :=
      tsum_nonneg (fun ν => mul_nonneg (hβ ν) (pow_nonneg hf.le _))
    have hMts : 0 ≤ ∑' ν, M₁ ν * f ^ additiveFastDegree ν :=
      tsum_nonneg (fun ν => mul_nonneg (hM₁ ν) (pow_nonneg hf.le _))
    positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, c', M, hK, hc', ?_, ?_, ?_, ?_⟩
  · intro J ν
    dsimp [M]
    exact mul_nonneg
      (add_nonneg (mul_nonneg hLβ.le (hβ ν)) (mul_nonneg hLm.le (hM₁ ν)))
      (mul_nonneg (pow_nonneg hK₀.le _) (Nat.cast_nonneg _))
  · intro J
    have hcomb : Summable (fun ν =>
        (Lβ * β ν + Lm * M₁ ν) * f ^ additiveFastDegree ν) := by
      have hsum0 := (hβsumf.mul_left Lβ).add (hM₁sumf.mul_left Lm)
      convert hsum0 using 1 <;> ext ν <;> ring
    simpa [M, mul_assoc, mul_left_comm, mul_comm] using
      hcomb.mul_left (K₀ ^ (J + 1) * (J.factorial : ℝ))
  · intro J
    have hcomb : Summable (fun ν =>
        (Lβ * β ν + Lm * M₁ ν) * f ^ additiveFastDegree ν) := by
      have hsum0 := (hβsumf.mul_left Lβ).add (hM₁sumf.mul_left Lm)
      convert hsum0 using 1 <;> ext ν <;> ring
    have hcombSum :
        (∑' ν, (Lβ * β ν + Lm * M₁ ν) * f ^ additiveFastDegree ν) = L := by
      dsimp [L]
      have h1 := hβsumf.mul_left Lβ
      have h2 := hM₁sumf.mul_left Lm
      calc
        (∑' ν, (Lβ * β ν + Lm * M₁ ν) * f ^ additiveFastDegree ν) =
            ∑' ν, (Lβ * (β ν * f ^ additiveFastDegree ν) +
              Lm * (M₁ ν * f ^ additiveFastDegree ν)) := by
                congr 1
                funext ν
                ring
        _ = (∑' ν, Lβ * (β ν * f ^ additiveFastDegree ν)) +
              ∑' ν, Lm * (M₁ ν * f ^ additiveFastDegree ν) := h1.tsum_add h2
        _ = Lβ * (∑' ν, β ν * f ^ additiveFastDegree ν) +
              Lm * (∑' ν, M₁ ν * f ^ additiveFastDegree ν) := by
                rw [tsum_mul_left, tsum_mul_left]
        _ = _ := rfl
    have hsumM :
        (∑' ν, M J ν * f ^ additiveFastDegree ν) =
          (K₀ ^ (J + 1) * (J.factorial : ℝ)) * L := by
      calc
        _ = ∑' ν, (K₀ ^ (J + 1) * (J.factorial : ℝ)) *
              ((Lβ * β ν + Lm * M₁ ν) * f ^ additiveFastDegree ν) := by
                congr 1
                funext ν
                simp [M]
                ring
        _ = (K₀ ^ (J + 1) * (J.factorial : ℝ)) * L := by
              rw [tsum_mul_left, hcombSum]
    have hU : 1 ≤ max 1 L := le_max_left _ _
    have hUpow : max 1 L ≤ (max 1 L) ^ (J + 1) := by
      calc
        max 1 L = (max 1 L) ^ 1 := by simp
        _ ≤ (max 1 L) ^ (J + 1) :=
          pow_le_pow_right₀ hU (by omega)
    have hsumBound :
        (K₀ ^ (J + 1) * (J.factorial : ℝ)) * L ≤
          K ^ (J + 1) * (J.factorial : ℝ) := by
      calc
        (K₀ ^ (J + 1) * (J.factorial : ℝ)) * L ≤
            (K₀ ^ (J + 1) * (J.factorial : ℝ)) * (max 1 L) ^ (J + 1) :=
              mul_le_mul_of_nonneg_left
                (le_trans (le_max_right _ _) hUpow) (by positivity)
        _ = K ^ (J + 1) * (J.factorial : ℝ) := by
              dsimp [K]
              rw [mul_pow]
              ring
    rw [hsumM]
    exact hsumBound
  · intro upper q R qArg w z word J ν hq hR hword hJ hJc hworking
    rcases hworking with ⟨hpoint, hzbox, hworkball⟩
    have hJpos : 0 < (J : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hJ)
    have hw0 : 0 < ‖w‖ := by
      have hprod : 0 < c' * ‖w‖ := lt_of_lt_of_le hJpos hJc
      exact (mul_pos_iff_of_pos_left hc').mp hprod
    have hq1 : 1 < q := lt_trans T.geometry.threshold_large hq
    have hq0 : 0 < q := by linarith
    have hzR : qArg ∈ T.geometry.innerRoom upper q R := hpoint.1
    have hrad : 0 < T.geometry.padding / 2 * ‖w‖ :=
      mul_pos (div_pos T.geometry.padding_positive (by norm_num)) hw0
    have hwR : w ∈ additivePolygon T.geometry.factor T.geometry.slope
        T.geometry.obstacle T.geometry.tilt q R upper := by
      exact hworkball (Metric.mem_ball_self hrad)
    have hballR : Metric.ball w (min (T.geometry.padding / 2) (1 / 2) * ‖w‖) ⊆
        additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
          T.geometry.tilt q R upper := by
      intro x hx
      have hdist : dist x w < min (T.geometry.padding / 2) (1 / 2) * ‖w‖ :=
        Metric.mem_ball.mp hx
      have hle : min (T.geometry.padding / 2) (1 / 2) * ‖w‖ ≤
          T.geometry.padding / 2 * ‖w‖ :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
      exact hworkball (Metric.mem_ball.mpr (lt_of_lt_of_le hdist hle))
    let mx := max ‖w‖ q
    let Rt := min R (16 * mx)
    have hmxq : q ≤ mx := le_max_right _ _
    have hmxw : ‖w‖ ≤ mx := le_max_left _ _
    have hRt4 : 4 * q < Rt := by
      dsimp [Rt]
      apply lt_min hR
      nlinarith [hmxq, hq0]
    have hRtR : Rt ≤ R := min_le_left _ _
    have hsmallRt : Rt = R ∨ 2 * ‖w‖ ≤ Rt := by
      rcases le_total R (16 * mx) with h | h
      · left
        dsimp [Rt]
        exact min_eq_left h
      · right
        rw [show Rt = 16 * mx from min_eq_right h]
        nlinarith [hmxw]
    obtain ⟨hzRt, hwRt, hballRt⟩ :=
      Hilbert16.AdditiveA.anchor_change_geometry T.geometry hq1 hRt4 hRtR
        hzR hwR hworkball hsmallRt
    have hc'cc : c' ≤ cc := min_le_left _ _
    have hc'ca : c' ≤ ca := min_le_right _ _
    have hJcc : (J : ℝ) ≤ cc * ‖w‖ := by
      calc
        (J : ℝ) ≤ c' * ‖w‖ := hJc
        _ ≤ cc * ‖w‖ := mul_le_mul_of_nonneg_right hc'cc (norm_nonneg _)
    have hJca : (J : ℝ) ≤ ca * ‖w‖ := by
      calc
        (J : ℝ) ≤ c' * ‖w‖ := hJc
        _ ≤ ca * ‖w‖ := mul_le_mul_of_nonneg_right hc'ca (norm_nonneg _)
    have hη₁a : η₁ ≤ ηa := min_le_left _ _
    have hη₁stateBox : η₁ ≤ min T.stateRadius F.ordinaryRadius / 8 := min_le_right _ _
    have hη₁param : η₁ ≤ T.parameterRadius :=
      hη₁a.trans (hηaT.trans (min_le_left _ _))
    have hη₁state : η₁ ≤ T.stateRadius := by
      calc
        η₁ ≤ min T.stateRadius F.ordinaryRadius / 8 := hη₁stateBox
        _ ≤ T.stateRadius := by nlinarith [min_le_left T.stateRadius F.ordinaryRadius]
    have hηfar : η₁ ≤ min T.parameterRadius (T.stateRadius / 8) := by
      apply le_min hη₁param
      exact hη₁stateBox.trans
        (div_le_div_of_nonneg_right (min_le_left T.stateRadius F.ordinaryRadius) (by norm_num))
    let e : AdditiveBSlowEntry S := ⟨kind, r.index ν, d⟩
    let E : Bool → ℝ → ℝ → ℂ → ℂ → AdditiveBSlowArguments S → ℂ :=
      fun up q' R' z' w' a => T.entry e up q' R'
        (additiveBSlowPoint S z' w' a)
    let g : Bool → ℝ → ℝ → ℂ → ℂ → AdditiveBSlowArguments S → ℂ :=
      fun up q' R' z' w' a => additiveBSlowPartial T (residualFormalCoeffs S) e J up q' R'
        (additiveBSlowPoint S z' w' a)
    have hE : ∀ R₁ : ℝ, 4 * q < R₁ → R₁ ≤ R →
        qArg ∈ T.geometry.innerRoom upper q R₁ →
        w ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
          T.geometry.tilt q R₁ upper →
        AnalyticOnNhd ℂ (E upper q R₁ qArg w)
          (radialProfileBox S.slow (additiveBSlowCenter S) ρa η₁ R₁) := by
      intro R₁ hR₁ hR₁R hz₁ hw₁ a ha
      have hwdomain : w ∈ T.geometry.domain upper q R₁ := by
        change w ∈ additiveExtendedPolygon T.geometry.factor T.geometry.slope
          T.geometry.obstacle T.geometry.tilt T.geometry.vertexRadius q R₁ upper
        exact Or.inl (Or.inl hw₁)
      have haDomain := additiveBSlowPoint_mem_parameterDomain_private T hz₁ hwdomain
        hρaT hη₁param hη₁state ha
      have hentry := residual_entry_analytic T e upper q R₁ hq hR₁
      exact AnalyticAt.comp (f := fun a' => additiveBSlowPoint S qArg w a')
        (hentry _ haDomain)
        (analyticOnNhd_additiveBSlowPoint_private S qArg w a (Set.mem_univ a))
    have hg : ∀ R₁ : ℝ, 4 * q < R₁ → R₁ ≤ R →
        qArg ∈ T.geometry.innerRoom upper q R₁ →
        w ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
          T.geometry.tilt q R₁ upper →
        AnalyticOnNhd ℂ (g upper q R₁ qArg w)
          (radialProfileBox S.slow (additiveBSlowCenter S) ρa η₁ R₁) := by
      intro R₁ hR₁ hR₁R hz₁ hw₁ a ha
      have hwdomain : w ∈ T.geometry.domain upper q R₁ := by
        change w ∈ additiveExtendedPolygon T.geometry.factor T.geometry.slope
          T.geometry.obstacle T.geometry.tilt T.geometry.vertexRadius q R₁ upper
        exact Or.inl (Or.inl hw₁)
      have hpartial := additiveBSlowPartial_analytic T F hFcoef e J hq hR₁
        hρa hρaT hρaF hηaT hηaF hz₁ hwdomain
      rcases ha with ⟨haProfile, haOrd⟩
      exact hpartial a ⟨haProfile, haOrd.trans_le hη₁a⟩
    have hanchor : ∀ R₁ R₂ : ℝ, 4 * q < R₁ → R₁ ≤ R₂ → R₂ ≤ R →
        qArg ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
          T.geometry.tilt q R₁ upper →
        w ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
          T.geometry.tilt q R₁ upper →
        ∀ a, g upper q R₂ qArg w a = g upper q R₁ qArg w a := by
      intro R₁ R₂ hR₁ hR₁₂ hR₂ hz₁ hw₁ a
      change additiveBSlowPartial T (residualFormalCoeffs S) e J upper q R₂
          (additiveBSlowPoint S qArg w a) =
        additiveBSlowPartial T (residualFormalCoeffs S) e J upper q R₁
          (additiveBSlowPoint S qArg w a)
      exact additiveBSlowPartial_anchor T (residualFormalCoeffs S) e J hq hR₁ hR₁₂
        (x := additiveBSlowPoint S qArg w a) hz₁ hw₁
    let Bc := β ν * (K₁ ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ)))
    have hBc : 0 ≤ Bc := by
      dsimp [Bc]
      exact mul_nonneg (hβ ν)
        (mul_nonneg
          (mul_nonneg (pow_nonneg (le_trans (by norm_num) hK₁) _) (Nat.cast_nonneg _))
          (Real.rpow_nonneg (norm_nonneg _) _))
    have hcoreJet : ∀ a ∈ radialProfileBox S.slow (additiveBSlowCenter S) ρa η₁ Rt,
        ‖E upper q Rt qArg w a - g upper q Rt qArg w a‖ ≤ Bc := by
      intro a ha
      have hbound := hcore upper q Rt hq hRt4 qArg w a J hzRt hballRt ha hJ hJcc ν
      simpa [E, g, Bc, e] using hbound
    have hfarJet : ∀ R₁ R₂ : ℝ, 4 * q < R₁ → 16 * max ‖w‖ q ≤ R₁ →
        R₁ ≤ R₂ → qArg ∈ T.geometry.innerRoom upper q R₁ →
        w ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
          T.geometry.tilt q R₁ upper →
        ∀ a ∈ radialProfileBox S.slow (additiveBSlowCenter S) ρa η₁ R₂,
          ‖E upper q R₂ qArg w a - E upper q R₁ qArg w a‖ ≤
            M₁ ν * Real.exp (-c₁ * R₁) := by
      intro R₁ R₂ hR₁ hlarge hR₁₂ hqArg₁ hw₁ a ha
      rcases ha with ⟨haProfile, haOrd⟩
      have haFar : a ∈ radialProfileBox S.slow (additiveBSlowCenter S)
          T.profileRadius (min T.parameterRadius (T.stateRadius / 8)) R₂ :=
        ⟨haProfile.trans_le hρaT, haOrd.trans_le hηfar⟩
      simpa [E, e, neg_mul] using hfar upper q R₁ R₂ hq hR₁ hR₁₂ qArg w hlarge
        hqArg₁ hw₁ a haFar ν
    let jetFactor := (max 1 (D / min (ρa / 2) (η₁ / 2))) ^ D
    have hmain := hanchored E g upper q R qArg w z 16 Bc (M₁ ν) word
      hq hR hzR hwR hworkball hzbox hword (by norm_num) hBc (hM₁ ν)
      (fun R₁ hR₁ hR₁R hz₁ hw₁ =>
        ⟨hE R₁ hR₁ hR₁R hz₁ hw₁, hg R₁ hR₁ hR₁R hz₁ hw₁⟩) hanchor
      (fun a ha => hcoreJet a ha)
      (fun R₁ R₂ hR₁ hlarge hR₁₂ hR₂ hqArg₁ hw₁ a ha =>
        hfarJet R₁ R₂ hR₁ hlarge hR₁₂ hqArg₁ hw₁ a ha)
    have hmain' :
        ‖complexProfileJet word (fun a => E upper q R qArg w a - g upper q R qArg w a) z‖ ≤
          Bc * jetFactor * (16 * mx) ^
              (radialJetWeight S.slow word : ℝ) +
            C * M₁ ν * Real.exp (-(c₁ / 2) * (16 * mx)) := by
      simpa [jetFactor, mx] using hmain
    let wt : ℝ := (radialJetWeight S.slow word : ℝ)
    have hwt := Hilbert16.AdditiveA.radialJetWeight_bounds S.slow word
    have hwtwd : wt ≤ wd := by
      dsimp [wt, wd, W]
      exact hwt.2.trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hword) hW)
    obtain ⟨hwa1, hwa2⟩ := lateral_weight_absorb_private
      T.geometry.obstacle_positive (by linarith [T.geometry.obstacle_small,
        T.geometry.tilt_small]) hq1.le
      (lateral_polygon_norm_lower_private T.geometry upper hq1 hwR)
      hwt.1 hwtwd
    have hJw : ‖w‖ ^ (-(J : ℝ)) * ‖w‖ ^ wt = ‖w‖ ^ (wt - (J : ℝ)) := by
      rw [← Real.rpow_add hw0]
      congr 1
      ring
    have h16pow : (16 : ℝ) ^ wt ≤ 16 ^ wd :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hwtwd
    have hAwt : (16 * mx) ^ wt ≤ 16 ^ wd * (P * ‖w‖ ^ wt) := by
      have hmx1 : 1 ≤ mx := hq1.le.trans hmxq
      rw [Real.mul_rpow (by norm_num) (le_of_lt (lt_of_lt_of_le zero_lt_one hmx1))]
      calc
        16 ^ wt * mx ^ wt ≤ 16 ^ wd * mx ^ wt :=
          mul_le_mul_of_nonneg_right h16pow
            (Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le zero_lt_one hmx1)) _)
        _ ≤ 16 ^ wd * (P * ‖w‖ ^ wt) :=
          mul_le_mul_of_nonneg_left hwa1 (Real.rpow_nonneg (by norm_num) _)
    have hK₁pow : K₁ ^ (J + 1) ≤ K₀ ^ (J + 1) :=
      pow_le_pow_left₀ (by linarith [hK₁]) (le_max_left _ _) _
    have hKapow : Ka ^ (J + 1) ≤ K₀ ^ (J + 1) :=
      pow_le_pow_left₀ (by linarith [hKa]) (le_max_right _ _) _
    have hfac : 0 ≤ (J.factorial : ℝ) := Nat.cast_nonneg _
    have hnormwt : 0 ≤ ‖w‖ ^ (wt - (J : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    have hcoreTerm :
        Bc * jetFactor * (16 * mx) ^ wt ≤
          (Lβ * β ν) * (K₀ ^ (J + 1) * (J.factorial : ℝ)) *
            ‖w‖ ^ (wt - (J : ℝ)) := by
      calc
        Bc * jetFactor * (16 * mx) ^ wt ≤
            Bc * jetFactor * (16 ^ wd * (P * ‖w‖ ^ wt)) :=
              mul_le_mul_of_nonneg_left hAwt (by positivity)
        _ = β ν * jetFactor * 16 ^ wd * P *
              (K₁ ^ (J + 1) * (J.factorial : ℝ) *
                (‖w‖ ^ (-(J : ℝ)) * ‖w‖ ^ wt)) := by
              dsimp [Bc, jetFactor]
              ring
        _ = (Lβ * β ν) * (K₁ ^ (J + 1) * (J.factorial : ℝ)) *
              ‖w‖ ^ (wt - (J : ℝ)) := by
              rw [hJw]
              dsimp [Lβ, X, P]
              ring
        _ ≤ (Lβ * β ν) * (K₀ ^ (J + 1) * (J.factorial : ℝ)) *
              ‖w‖ ^ (wt - (J : ℝ)) := by
              have hcoef : 0 ≤ Lβ * β ν * (J.factorial : ℝ) *
                  ‖w‖ ^ (wt - (J : ℝ)) :=
                mul_nonneg (mul_nonneg (mul_nonneg hLβ.le (hβ ν)) hfac) hnormwt
              calc
                (Lβ * β ν) * (K₁ ^ (J + 1) * (J.factorial : ℝ)) *
                    ‖w‖ ^ (wt - (J : ℝ)) =
                    (Lβ * β ν * (J.factorial : ℝ) *
                      ‖w‖ ^ (wt - (J : ℝ))) * K₁ ^ (J + 1) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left hK₁pow hcoef
                _ = _ := by ring
    have hexpRate :
        Real.exp (-(c₁ / 2) * (16 * mx)) ≤ Real.exp (-(8 * c₁ * ‖w‖)) := by
      apply Real.exp_le_exp.mpr
      have hmxw : ‖w‖ ≤ mx := le_max_left _ _
      nlinarith [hc₁.le, hmxw]
    have hexpGevrey := habs ‖w‖ J hw0 hJ hJca
    have hCM : 0 ≤ C * M₁ ν := mul_nonneg hC.le (hM₁ ν)
    have hneighTerm :
        C * M₁ ν * Real.exp (-(c₁ / 2) * (16 * mx)) ≤
          (Lm * M₁ ν) * (K₀ ^ (J + 1) * (J.factorial : ℝ)) *
            ‖w‖ ^ (wt - (J : ℝ)) := by
      calc
        C * M₁ ν * Real.exp (-(c₁ / 2) * (16 * mx)) ≤
            C * M₁ ν * Real.exp (-(8 * c₁ * ‖w‖)) :=
              mul_le_mul_of_nonneg_left hexpRate (by positivity)
        _ ≤ C * M₁ ν * (Ka ^ (J + 1) * (J.factorial : ℝ) *
              ‖w‖ ^ (-(J : ℝ))) :=
              mul_le_mul_of_nonneg_left hexpGevrey hCM
        _ ≤ C * M₁ ν * (Ka ^ (J + 1) * (J.factorial : ℝ) *
              (‖w‖ ^ (-(J : ℝ)) * (P * ‖w‖ ^ wt))) := by
              have hbase : 0 ≤ Ka ^ (J + 1) * (J.factorial : ℝ) :=
                mul_nonneg (pow_nonneg (by linarith [hKa]) _) hfac
              have hnegpow : 0 ≤ ‖w‖ ^ (-(J : ℝ)) :=
                Real.rpow_nonneg (norm_nonneg _) _
              have hinsert :
                  Ka ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ)) ≤
                    Ka ^ (J + 1) * (J.factorial : ℝ) *
                      (‖w‖ ^ (-(J : ℝ)) * (P * ‖w‖ ^ wt)) := by
                have hle := le_mul_of_one_le_right hnegpow hwa2
                exact mul_le_mul_of_nonneg_left hle hbase
              exact mul_le_mul_of_nonneg_left hinsert hCM
        _ = (Lm * M₁ ν) * (Ka ^ (J + 1) * (J.factorial : ℝ)) *
              (‖w‖ ^ (-(J : ℝ)) * ‖w‖ ^ wt) := by
              dsimp [Lm, P]
              ring
        _ = (Lm * M₁ ν) * (Ka ^ (J + 1) * (J.factorial : ℝ)) *
              ‖w‖ ^ (wt - (J : ℝ)) := by
              rw [hJw]
        _ ≤ (Lm * M₁ ν) * (K₀ ^ (J + 1) * (J.factorial : ℝ)) *
              ‖w‖ ^ (wt - (J : ℝ)) := by
              have hcoef : 0 ≤ Lm * M₁ ν * (J.factorial : ℝ) *
                  ‖w‖ ^ (wt - (J : ℝ)) :=
                mul_nonneg (mul_nonneg (mul_nonneg hLm.le (hM₁ ν)) hfac) hnormwt
              calc
                (Lm * M₁ ν) * (Ka ^ (J + 1) * (J.factorial : ℝ)) *
                    ‖w‖ ^ (wt - (J : ℝ)) =
                    (Lm * M₁ ν * (J.factorial : ℝ) *
                      ‖w‖ ^ (wt - (J : ℝ))) * Ka ^ (J + 1) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left hKapow hcoef
                _ = _ := by ring
    have hjetBound :
        ‖complexProfileJet word (fun a => E upper q R qArg w a - g upper q R qArg w a) z‖ ≤
          M J ν * ‖w‖ ^ (wt - (J : ℝ)) := by
      calc
        _ ≤ Bc * jetFactor * (16 * mx) ^ wt +
              C * M₁ ν * Real.exp (-(c₁ / 2) * (16 * mx)) := hmain'
        _ ≤ (Lβ * β ν) * (K₀ ^ (J + 1) * (J.factorial : ℝ)) *
                ‖w‖ ^ (wt - (J : ℝ)) +
              (Lm * M₁ ν) * (K₀ ^ (J + 1) * (J.factorial : ℝ)) *
                ‖w‖ ^ (wt - (J : ℝ)) := add_le_add hcoreTerm hneighTerm
        _ = M J ν * ‖w‖ ^ (wt - (J : ℝ)) := by
              dsimp [M]
              ring
    simpa [E, g, wt] using hjetBound

end Hilbert16.AdditiveB
