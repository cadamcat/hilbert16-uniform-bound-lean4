import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComparisonDefs
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.GeomProfileCongr
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualAnchorWide
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualCongr
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerPointMem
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
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Anchor stability of the residual tails at the inner point -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom InnerValid chargeArguments)
open scoped BigOperators

private lemma residualOuterModulus_ge (θ₀ R : ℝ) :
    2 * R ≤ residualOuterModulus θ₀ R ∧ 4 * θ₀ ≤ residualOuterModulus θ₀ R := by
  unfold residualOuterModulus
  exact ⟨le_max_left _ _, le_max_right _ _⟩

private lemma residualOuterModulus_mono {θ₀ R R' : ℝ} (h : R ≤ R') :
    residualOuterModulus θ₀ R ≤ residualOuterModulus θ₀ R' := by
  unfold residualOuterModulus
  exact max_le_max (by linarith) le_rfl

/-- The outer modulus of an anchor at most `Ranchor` is at most twice that anchor, or at most four times a clock
larger than the charge threshold. -/
private lemma residualOuter_anchor_case {θ₀ R Ranchor qn : ℝ} (hθ : θ₀ < qn) (hR : R ≤ Ranchor) :
    residualOuterModulus θ₀ R ≤ 2 * Ranchor ∨ residualOuterModulus θ₀ R ≤ 4 * qn := by
  unfold residualOuterModulus
  by_cases h : 2 * R ≤ 4 * θ₀
  · right
    rw [max_eq_right h]
    linarith
  · left
    rw [max_eq_left (not_le.mp h).le]
    linarith

/-- The midpoint of the admissible window is an inner modulus for the outer modulus of the anchor. -/
private lemma residualInnerModulus_admissible {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    {θ₀ : ℝ} {q : ℂ} {R : ℝ} (hθ : T.geometry.threshold < θ₀) (hqθ : θ₀ ≤ ‖q‖)
    (hqR : ‖q‖ < residualOuterModulus θ₀ R) :
    ResidualInnerAdmissible T q (residualInnerModulus T θ₀ q R) (residualOuterModulus θ₀ R) := by
  have hq0 : 0 < ‖q‖ := by linarith [T.geometry.threshold_large]
  have hR4 : θ₀ * 4 ≤ residualOuterModulus θ₀ R := by
    simpa [mul_comm] using (residualOuterModulus_ge θ₀ R).2
  have hθdiv : θ₀ ≤ residualOuterModulus θ₀ R / 4 :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2 hR4
  have hθR : T.geometry.threshold < residualOuterModulus θ₀ R / 4 := by linarith
  have hb1 : T.geometry.threshold < min ‖q‖ (residualOuterModulus θ₀ R / 4) :=
    lt_min (by linarith) hθR
  have hb2 : ‖q‖ / 4 < min ‖q‖ (residualOuterModulus θ₀ R / 4) :=
    lt_min (by nlinarith) (by nlinarith)
  have hab : max T.geometry.threshold (‖q‖ / 4) < min ‖q‖ (residualOuterModulus θ₀ R / 4) :=
    max_lt hb1 hb2
  have hlo := le_max_left T.geometry.threshold (‖q‖ / 4)
  have hhi := le_max_right T.geometry.threshold (‖q‖ / 4)
  have hminq := min_le_left ‖q‖ (residualOuterModulus θ₀ R / 4)
  have hminR := min_le_right ‖q‖ (residualOuterModulus θ₀ R / 4)
  unfold ResidualInnerAdmissible residualInnerModulus
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith [hθdiv]

private lemma residualInnerModulus_mono {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    {θ₀ : ℝ} {q : ℂ} {R R' : ℝ}
    (h : residualOuterModulus θ₀ R ≤ residualOuterModulus θ₀ R') :
    residualInnerModulus T θ₀ q R ≤ residualInnerModulus T θ₀ q R' := by
  unfold residualInnerModulus
  have hmin : min ‖q‖ (residualOuterModulus θ₀ R / 4) ≤
      min ‖q‖ (residualOuterModulus θ₀ R' / 4) :=
    min_le_min le_rfl (by linarith)
  linarith

private lemma residual_param_parts {S : AdditiveBSpec} (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ) (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S)
    (hx : x ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R) :
    x.1.1 ∈ G.innerRoom upper q R ∧ x.1.2.1 ∈ G.domain upper q R ∧
      x.1.2.2 ∈ radialProfileBox S.slow (complexify S.parameterCenter)
        profileRadius parameterRadius R ∧
      ‖x.2 - (S.stateCenter : ℂ)‖ < stateRadius := by
  simpa only [additiveBParameterDomain, Set.mem_ofPred_eq] using hx

/-- A point of modulus less than the anchor cannot meet a vertex disk, so membership in the extended polygon
is membership in the polygon. -/
private lemma residual_small_in_polygon (G : AdditiveLateralGeometry) (upper : Bool) {q R : ℝ} {w : ℂ}
    (hR : 1 ≤ R) (hw : ‖w‖ < R) (hdom : w ∈ G.domain upper q R) :
    w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
  have hf : (8 : ℝ) < G.factor := G.factor_large
  have hv : G.vertexRadius < 1 / 8 := G.vertexRadius_small
  have hgap : G.vertexRadius < G.factor * R - ‖w‖ := by nlinarith
  have hpos_norm : ‖((G.factor * R : ℝ) : ℂ)‖ = G.factor * R := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
  have hneg_norm : ‖(-(G.factor * R : ℝ) : ℂ)‖ = G.factor * R := by
    rw [norm_neg, hpos_norm]
  have hnot_pos : w ∉ Metric.ball ((G.factor * R : ℝ) : ℂ) G.vertexRadius := by
    intro hb
    rw [Metric.mem_ball, dist_eq_norm] at hb
    have hlower : G.factor * R - ‖w‖ ≤ ‖((G.factor * R : ℝ) : ℂ) - w‖ := by
      calc
        G.factor * R - ‖w‖ = ‖((G.factor * R : ℝ) : ℂ)‖ - ‖w‖ := by rw [hpos_norm]
        _ ≤ ‖((G.factor * R : ℝ) : ℂ) - w‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev] at hlower
    linarith
  have hnot_neg : w ∉ Metric.ball (-(G.factor * R : ℝ) : ℂ) G.vertexRadius := by
    intro hb
    rw [Metric.mem_ball, dist_eq_norm] at hb
    have hlower : G.factor * R - ‖w‖ ≤ ‖(-(G.factor * R : ℝ) : ℂ) - w‖ := by
      calc
        G.factor * R - ‖w‖ = ‖(-(G.factor * R : ℝ) : ℂ)‖ - ‖w‖ := by rw [hneg_norm]
        _ ≤ ‖(-(G.factor * R : ℝ) : ℂ) - w‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev] at hlower
    linarith
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon at hdom
  rw [Set.mem_union, Set.mem_union] at hdom
  rcases hdom with (hpoly | hneg) | hpos
  · exact hpoly
  · exact absurd hneg hnot_neg
  · exact absurd hpos hnot_pos

private lemma norm_fastMonomial_le {n : ℕ} (v : ComplexSpace n) (μ : Fin n → ℕ) :
    ‖fastMonomial v μ‖ ≤ ‖v‖ ^ additiveFastDegree μ := by
  simp only [fastMonomial, norm_prod, norm_pow, additiveFastDegree]
  calc
    ∏ i, ‖v i‖ ^ μ i ≤ ∏ i, ‖v‖ ^ μ i := Finset.prod_le_prod₀
      (fun i _ => pow_nonneg (norm_nonneg _) _)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) _)
    _ = ‖v‖ ^ ∑ i, μ i := Finset.prod_pow_eq_pow_sum Finset.univ μ ‖v‖

/-- At one outer modulus, coefficients of a common point agree at two admissible inner moduli. -/
private lemma residual_coeff_same_point {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (kind upper : Bool) {q₁ q₂ R₀ : ℝ} (h₁ : T.geometry.threshold < q₁) (h₁R : 4 * q₁ < R₀)
    (h₂ : T.geometry.threshold < q₂) (h₂R : 4 * q₂ < R₀) (hq : q₁ ≤ q₂)
    {z ζ : ℂ} {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)} {u : ℂ}
    (hz₁ : z ∈ T.geometry.innerRoom upper q₁ R₀) (hz₂ : z ∈ T.geometry.innerRoom upper q₂ R₀)
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) T.profileRadius
      T.parameterRadius R₀)
    (hre : 0 < z.re) (hζ : ζ ∈ T.geometry.domain upper q₂ R₀)
    (hu : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius) (μ : AdditiveFastIndex S) :
    residualCoefficientOf T kind upper q₁ R₀ μ ((z, ζ, a), u) =
      residualCoefficientOf T kind upper q₂ R₀ μ ((z, ζ, a), u) := by
  have hprof :=
    geometryProfiles_congr (p := S.ordinaryDimension) T.geometry S.slow upper h₁ h₁R h₂ h₂R hq
      (z₁ := z) (z₂ := z) (a₁ := a) (a₂ := a) hz₁ hz₂ hre hre
      (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨ht, hd⟩ := residual_moduli_congr T upper h₁ h₁R h₂ h₂R hq hz₁ hz₂ ha ha hprof
    (fun _ => rfl) μ hu ζ hζ
  unfold residualCoefficientOf
  split_ifs
  · exact ht
  · exact hd

/-- Fixed-right tails at one outer modulus agree when every coefficient does. -/
private lemma residual_rightTail_of_coeff {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (kind : Bool) (n : Fin S.right.count → ℕ) (upper : Bool) {q₁ q₂ R₀ : ℝ} (x : AdditiveBPoint S)
    (E : ComplexSpace S.left.count) (h₁ : T.geometry.threshold < q₁) (h₁R : 4 * q₁ < R₀)
    (h₂ : T.geometry.threshold < q₂) (h₂R : 4 * q₂ < R₀)
    (hx₁ : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q₁ R₀)
    (hx₂ : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q₂ R₀)
    (hE : ‖E‖ < T.fastRadius)
    (hcoeff : ∀ m : Fin S.left.count → ℕ,
      residualCoefficientOf T kind upper q₁ R₀ (Fin.append m n) x =
        residualCoefficientOf T kind upper q₂ R₀ (Fin.append m n) x) :
    T.rightTail kind n upper q₂ R₀ x E = T.rightTail kind n upper q₁ R₀ x E := by
  have hs₁ := T.right_tail_sum kind n upper q₁ R₀ x E h₁ h₁R hx₁ hE
  have hs₂ := T.right_tail_sum kind n upper q₂ R₀ x E h₂ h₂R hx₂ hE
  have hfun : (fun m : Fin S.left.count → ℕ =>
      (if kind then T.transformCoefficient upper q₁ R₀ (Fin.append m n) x else
        T.driftCoefficient upper q₁ R₀ (Fin.append m n) x) * fastMonomial E m) =
      (fun m : Fin S.left.count → ℕ =>
      (if kind then T.transformCoefficient upper q₂ R₀ (Fin.append m n) x else
        T.driftCoefficient upper q₂ R₀ (Fin.append m n) x) * fastMonomial E m) := by
    funext m
    congr 1
    simpa [residualCoefficientOf] using hcoeff m
  exact hs₂.unique (hfun ▸ hs₁)

/-- Neighbouring anchors give fixed-right tails at the inner point within `e^{-c R}` (with a polynomial loss), uniformly in the state.
Proof sketch (as `AdditiveA.innerEntry_anchor`). The outer moduli `R₀ = residualOuterModulus θ₀ R ≤ R₀' ≤ 2 R₀`; move both inner
moduli to a common admissible `q₀` (`residual_moduli_congr`); compare the coefficients `t_{m,n}` at the two outer moduli at the inner point
(`residual_anchor_wide`: complex inner points, a summable majorant in `m`), and sum over the tail with `‖e^m‖ ≤ (fastRadius/8)^{|m|}`. For
bounded `R` (`2 R < 4 θ₀`) the outer moduli are within a bounded range: the constant absorbs it. Source: `06-additive.tex:594–664,970–976`. -/
theorem residualInnerEntry_anchor
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) (kind : Bool) (n : Fin S.right.count → ℕ) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    ∃ c A' P' : ℝ, 0 < c ∧ 0 < A' ∧ 0 < P' ∧
      ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ), 1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room → ‖z‖ ^ d * R' < 128 * ‖q‖ →
        u ∈ Metric.ball (S.stateCenter : ℂ) (residualStateRadius A) →
          ‖residualInnerEntry T θ₀ kind n upper R q z (additiveBComplexBounded C w) u - residualInnerEntry T θ₀ kind n upper R' q z (additiveBComplexBounded C w) u‖ ≤
            A' * (1 + R) ^ P' * Real.exp (-c * R) := by
  intro d r θ₀ α₀ room
  let req : AdditiveBTailRequest S := .right n
  obtain ⟨c₀, M, hc₀, hMnn, hsumM, hwide⟩ := residual_anchor_wide T kind req
  let K : ℝ := ∑' ν, M ν * (T.fastRadius / 2) ^ additiveFastDegree ν
  have hK0 : 0 ≤ K :=
    tsum_nonneg fun ν => mul_nonneg (hMnn ν) (pow_nonneg (div_nonneg T.fastRadius_positive.le (by norm_num)) _)
  refine ⟨2 * c₀, K + 1, 1, by linarith, by linarith, by norm_num, ?_⟩
  intro R R' q z w u hR hRR hR2 hqmem hqR hz hw hcap hu
  have hθ3 : (3 : ℝ) ≤ θ₀ := le_max_left _ _
  have hθg : T.geometry.threshold < θ₀ :=
    lt_of_le_of_lt (le_max_right (1 : ℝ) T.geometry.threshold)
      (lt_of_lt_of_le Pc.threshold_large (le_max_right (3 : ℝ) Pc.threshold))
  have hqre : θ₀ < q.re := hqmem.1
  have hqθ : θ₀ < ‖q‖ := lt_of_lt_of_le hqre (Complex.re_le_norm q)
  have hInner : InnerValid θ₀ α₀ upper d r R' q z := by
    unfold InnerValid
    exact ⟨hqmem, by linarith, hz, hcap⟩
  have hu0 : ‖u - (S.stateCenter : ℂ)‖ < A.formal.ordinaryRadius / 2 := by
    rw [Metric.mem_ball, dist_eq_norm, residualStateRadius] at hu
    exact hu
  have hu4 : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius / 4 := by
    have hord := A.formal.ordinaryRoom
    rw [lt_min_iff] at hord
    linarith [hord.2, T.stateRadius_positive]
  have huT : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by
    linarith [T.stateRadius_positive]
  set y := additiveBComplexBounded C w
  set q₁ : ℝ := residualInnerModulus T θ₀ q R
  set q₂ : ℝ := residualInnerModulus T θ₀ q R'
  set R₀ : ℝ := residualOuterModulus θ₀ R
  set R₀' : ℝ := residualOuterModulus θ₀ R'
  set x : AdditiveBPoint S := residualInnerPoint S q z y u
  set E : ComplexSpace S.left.count := y.2.2.1
  have hR₀2 : 2 * R ≤ R₀ := (residualOuterModulus_ge θ₀ R).1
  have hR₀4 : 4 * θ₀ ≤ R₀ := (residualOuterModulus_ge θ₀ R).2
  have hR₀1 : (1 : ℝ) ≤ R₀ := by linarith
  have hR₀'1 : (1 : ℝ) ≤ R₀' := by
    have h4 : 4 * θ₀ ≤ R₀' := (residualOuterModulus_ge θ₀ R').2
    linarith
  have hRR₀ : R₀ ≤ R₀' := residualOuterModulus_mono hRR
  have hq12 : q₁ ≤ q₂ := residualInnerModulus_mono T hRR₀
  have hqR₀ : ‖q‖ < R₀ := by linarith
  have hqR₀' : ‖q‖ < R₀' := by
    have h2 : 2 * R' ≤ R₀' := (residualOuterModulus_ge θ₀ R').1
    linarith
  have hadm₁ := residualInnerModulus_admissible T hθg hqθ.le hqR₀
  have hadm₂ := residualInnerModulus_admissible T hθg hqθ.le hqR₀'
  have hadm₁' : ResidualInnerAdmissible T q q₁ R₀' := by
    obtain ⟨hth, hq4, hqq, h4⟩ := hadm₁
    exact ⟨hth, hq4, hqq, lt_of_lt_of_le h4 hRR₀⟩
  have hcase₁ := residualOuter_anchor_case (θ₀ := θ₀) (R := R) (Ranchor := R') (qn := ‖q‖) hqθ hRR
  have hcase₂ := residualOuter_anchor_case (θ₀ := θ₀) (R := R') (Ranchor := R') (qn := ‖q‖) hqθ le_rfl
  have hmem₁ := residualInnerPoint_mem P hc' hcc Pc C upper R' q₁ R₀ q z w u hInner hw hadm₁ hcase₁ huT
  have hmem₁' := residualInnerPoint_mem P hc' hcc Pc C upper R' q₁ R₀' q z w u hInner hw hadm₁' hcase₂ huT
  have hmem₂ := residualInnerPoint_mem P hc' hcc Pc C upper R' q₂ R₀' q z w u hInner hw hadm₂ hcase₂ huT
  obtain ⟨hx₁, -, hhalf, hqlt₁, hE8⟩ := hmem₁
  obtain ⟨hx₁', -, -, -, -⟩ := hmem₁'
  obtain ⟨hx₂, -, -, hqlt₂, -⟩ := hmem₂
  obtain ⟨hinner₁, hdom₁, hbox₁, -⟩ :=
    residual_param_parts T.geometry T.profileRadius T.parameterRadius T.stateRadius upper q₁ R₀ x hx₁
  obtain ⟨hinner₁', hdom₁', hbox₁', -⟩ :=
    residual_param_parts T.geometry T.profileRadius T.parameterRadius T.stateRadius upper q₁ R₀' x hx₁'
  obtain ⟨hinner₂, hdom₂, -, -⟩ :=
    residual_param_parts T.geometry T.profileRadius T.parameterRadius T.stateRadius upper q₂ R₀' x hx₂
  have hpoly₁ : q ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt q₁ R₀ upper :=
    residual_small_in_polygon T.geometry upper hR₀1 hqlt₁ hdom₁
  have hEfast : ‖E‖ < T.fastRadius := by
    have hf8 : A.formal.fastRadius / 8 < T.fastRadius := by
      nlinarith [A.formal.fastRoom, A.formal.fastRadius_positive]
    exact hE8.trans hf8
  have hE2 : ‖E‖ ≤ T.fastRadius / 2 := by
    have hf8 : A.formal.fastRadius / 8 < T.fastRadius / 2 := by
      nlinarith [A.formal.fastRoom, A.formal.fastRadius_positive]
    exact le_of_lt (hE8.trans hf8)
  obtain ⟨hth₁, -, -, h4₁⟩ := hadm₁
  obtain ⟨hth₂, -, -, h4₂⟩ := hadm₂
  have h4₁' : 4 * q₁ < R₀' := lt_of_lt_of_le h4₁ hRR₀
  have hcoeff : ∀ m : Fin S.left.count → ℕ,
      residualCoefficientOf T kind upper q₁ R₀' (Fin.append m n) x =
        residualCoefficientOf T kind upper q₂ R₀' (Fin.append m n) x := by
    intro m
    simpa [x, residualInnerPoint] using
      residual_coeff_same_point T kind upper hth₁ h4₁' hth₂ h4₂ hq12 hinner₁' hinner₂ hbox₁'
        hhalf hdom₂ huT (Fin.append m n)
  have hmove := residual_rightTail_of_coeff T kind n upper x E hth₁ h4₁' hth₂ h4₂ hx₁' hx₂ hEfast hcoeff
  have hs₀ := T.right_tail_sum kind n upper q₁ R₀ x E hth₁ h4₁ hx₁ hEfast
  have hs₀' := T.right_tail_sum kind n upper q₁ R₀' x E hth₁ h4₁' hx₁' hEfast
  have hsDiff := hs₀.sub hs₀'
  have hsumg : Summable (fun ν => M ν * (T.fastRadius / 2) ^ additiveFastDegree ν *
      Real.exp (-(c₀ * R₀))) := hsumM.mul_right _
  have htsum : ∑' ν, M ν * (T.fastRadius / 2) ^ additiveFastDegree ν * Real.exp (-(c₀ * R₀)) =
      K * Real.exp (-(c₀ * R₀)) := by
    rw [tsum_mul_right]
  have hg : HasSum (fun ν => M ν * (T.fastRadius / 2) ^ additiveFastDegree ν *
      Real.exp (-(c₀ * R₀))) (K * Real.exp (-(c₀ * R₀))) := by
    simpa [htsum] using hsumg.hasSum
  have hterm : ∀ m : Fin req.dimension → ℕ,
      ‖((if kind then T.transformCoefficient upper q₁ R₀ (Fin.append m n) x else
          T.driftCoefficient upper q₁ R₀ (Fin.append m n) x) -
        (if kind then T.transformCoefficient upper q₁ R₀' (Fin.append m n) x else
          T.driftCoefficient upper q₁ R₀' (Fin.append m n) x)) * fastMonomial E m‖ ≤
        M m * (T.fastRadius / 2) ^ additiveFastDegree m * Real.exp (-(c₀ * R₀)) := by
    intro m
    have hc := hwide upper q₁ R₀ R₀' (q / 2) q (residualInnerAmplitudes S q z y) u m
      hth₁ h4₁ hRR₀ hinner₁ hpoly₁ (le_of_lt hqlt₁) hbox₁' hu4
    have hmono := (norm_fastMonomial_le E m).trans
      (pow_le_pow_left₀ (norm_nonneg E) hE2 (additiveFastDegree m))
    have hsub : ((if kind then T.transformCoefficient upper q₁ R₀ (Fin.append m n) x else
          T.driftCoefficient upper q₁ R₀ (Fin.append m n) x) -
        (if kind then T.transformCoefficient upper q₁ R₀' (Fin.append m n) x else
          T.driftCoefficient upper q₁ R₀' (Fin.append m n) x)) * fastMonomial E m =
        (residualCoefficientOf T kind upper q₁ R₀ (req.index m) ((q / 2, q,
          residualInnerAmplitudes S q z y), u) -
          residualCoefficientOf T kind upper q₁ R₀' (req.index m) ((q / 2, q,
            residualInnerAmplitudes S q z y), u)) * fastMonomial E m := by
      simp [residualCoefficientOf, req, AdditiveBTailRequest.index, x, residualInnerPoint]
    rw [hsub, norm_mul]
    calc ‖residualCoefficientOf T kind upper q₁ R₀ (req.index m) ((q / 2, q,
            residualInnerAmplitudes S q z y), u) -
          residualCoefficientOf T kind upper q₁ R₀' (req.index m) ((q / 2, q,
            residualInnerAmplitudes S q z y), u)‖ * ‖fastMonomial E m‖
        ≤ (M m * Real.exp (-(c₀ * R₀))) * ‖fastMonomial E m‖ :=
          mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ ≤ (M m * Real.exp (-(c₀ * R₀))) * (T.fastRadius / 2) ^ additiveFastDegree m :=
          mul_le_mul_of_nonneg_left hmono (mul_nonneg (hMnn m) (Real.exp_nonneg _))
      _ = M m * (T.fastRadius / 2) ^ additiveFastDegree m * Real.exp (-(c₀ * R₀)) := by ring
  have hdiff_fun : (fun m : Fin S.left.count → ℕ =>
      (if kind then T.transformCoefficient upper q₁ R₀ (Fin.append m n) x else
        T.driftCoefficient upper q₁ R₀ (Fin.append m n) x) * fastMonomial E m -
      (if kind then T.transformCoefficient upper q₁ R₀' (Fin.append m n) x else
        T.driftCoefficient upper q₁ R₀' (Fin.append m n) x) * fastMonomial E m) =
      (fun m : Fin req.dimension → ℕ =>
      ((if kind then T.transformCoefficient upper q₁ R₀ (Fin.append m n) x else
          T.driftCoefficient upper q₁ R₀ (Fin.append m n) x) -
        (if kind then T.transformCoefficient upper q₁ R₀' (Fin.append m n) x else
          T.driftCoefficient upper q₁ R₀' (Fin.append m n) x)) * fastMonomial E m) := by
    funext m
    ring
  have hnorm : ‖T.rightTail kind n upper q₁ R₀ x E - T.rightTail kind n upper q₁ R₀' x E‖ ≤
      K * Real.exp (-(c₀ * R₀)) := by
    have hsDiff' := hdiff_fun ▸ hsDiff
    exact hsDiff'.norm_le_of_bounded hg hterm
  have hexp : Real.exp (-(c₀ * R₀)) ≤ Real.exp (-(2 * c₀) * R) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hR₀2 hc₀.le])
  unfold residualInnerEntry
  rw [hmove]
  rw [Real.rpow_one]
  calc ‖T.rightTail kind n upper q₁ R₀ x E - T.rightTail kind n upper q₁ R₀' x E‖
      ≤ K * Real.exp (-(c₀ * R₀)) := hnorm
    _ ≤ K * Real.exp (-(2 * c₀) * R) := mul_le_mul_of_nonneg_left hexp hK0
    _ ≤ (K + 1) * (1 + R) * Real.exp (-(2 * c₀) * R) := by
        have he : 0 ≤ Real.exp (-(2 * c₀) * R) := Real.exp_nonneg _
        have hgrow : K ≤ (K + 1) * (1 + R) := by nlinarith
        exact mul_le_mul_of_nonneg_right hgrow he

end Hilbert16.AdditiveB
