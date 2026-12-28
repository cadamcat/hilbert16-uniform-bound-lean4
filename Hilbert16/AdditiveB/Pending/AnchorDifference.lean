import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.ComparisonDefs
import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.AdditiveB.Pending.AnchorAgree
import Hilbert16.AdditiveB.Pending.CompositionDifference
import Hilbert16.AdditiveB.Pending.DriftDifference
import Hilbert16.AdditiveB.Pending.LowKernel
import Hilbert16.AdditiveB.Pending.ResidualFieldCauchy
import Hilbert16.AdditiveB.Pending.ResidualPureIncrement
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBDriftProduct
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldTaylor
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveResidualCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.DriftPositiveBalancedCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.TransformConstantZero
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Differences of the coefficients of two anchors, index by index -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma residual_polygon_anchor_subset (G : AdditiveLateralGeometry)
    {upper : Bool} {q R R' : ℝ} (hRR : R ≤ R') :
    additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ⊆
      additivePolygon G.factor G.slope G.obstacle G.tilt q R' upper := by
  intro w hw
  rcases hw with ⟨hleft, hright, hslope, hobstacle⟩
  refine ⟨?_, ?_, ?_, hobstacle⟩
  · have hfac : 0 < G.factor := by linarith [G.factor_large]
    nlinarith [mul_le_mul_of_nonneg_left hRR hfac.le]
  · have hfac : 0 < G.factor := by linarith [G.factor_large]
    nlinarith [mul_le_mul_of_nonneg_left hRR hfac.le]
  · have hfac : 0 < G.factor := by linarith [G.factor_large]
    have hslope0 : 0 ≤ G.slope := by linarith [G.slope_large]
    have hwidth : G.factor * R - |w.re| ≤ G.factor * R' - |w.re| := by
      nlinarith [mul_le_mul_of_nonneg_left hRR hfac.le]
    have hscaled := mul_le_mul_of_nonneg_left hwidth hslope0
    linarith

private lemma radialProfileBox_anchor_subset (S : SlowProfileList) {p : ℕ}
    (center : ComplexSpace p) {ρ η R R' : ℝ} (hR : 0 < R) (hRR : R ≤ R') :
    radialProfileBox S center ρ η R' ⊆ radialProfileBox S center ρ η R := by
  intro a ha
  simp only [radialProfileBox, Set.mem_setOf_eq] at ha ⊢
  rcases ha with ⟨haProf, haPar⟩
  refine ⟨?_, haPar⟩
  apply lt_of_le_of_lt ?_ haProf
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  have hfac :
      ‖(if 0 < additiveSlowWeight S i then
        (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ ≤
      ‖(if 0 < additiveSlowWeight S i then
        (Real.rpow R' (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ := by
    by_cases hi : 0 < additiveSlowWeight S i
    · have hp : Real.rpow R (additiveSlowWeight S i : ℝ) ≤
          Real.rpow R' (additiveSlowWeight S i : ℝ) :=
        Real.rpow_le_rpow hR.le hRR (by exact_mod_cast hi.le)
      simpa [hi, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hR.le _),
        abs_of_nonneg (Real.rpow_nonneg (le_trans hR.le hRR) _)] using hp
    · simp [hi]
  calc
    ‖a (Fin.castAdd p i) *
        (if 0 < additiveSlowWeight S i then
          (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ =
        ‖a (Fin.castAdd p i)‖ *
          ‖(if 0 < additiveSlowWeight S i then
            (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ := norm_mul _ _
    _ ≤ ‖a (Fin.castAdd p i)‖ *
          ‖(if 0 < additiveSlowWeight S i then
            (Real.rpow R' (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ :=
        mul_le_mul_of_nonneg_left hfac (norm_nonneg _)
    _ = ‖a (Fin.castAdd p i) *
        (if 0 < additiveSlowWeight S i then
          (Real.rpow R' (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ := (norm_mul _ _).symm
    _ ≤ ‖fun j : Fin (S.count + 1) => a (Fin.castAdd p j) *
        (if 0 < additiveSlowWeight S j then
          (Real.rpow R' (additiveSlowWeight S j : ℝ) : ℂ) else 1)‖ :=
            norm_le_pi_norm (fun j : Fin (S.count + 1) => a (Fin.castAdd p j) *
              (if 0 < additiveSlowWeight S j then
                (Real.rpow R' (additiveSlowWeight S j : ℝ) : ℂ) else 1)) i

private lemma residual_innerRoom_anchor_subset (G : AdditiveLateralGeometry)
    {upper : Bool} {q R R' : ℝ} (hRR : R ≤ R') :
    G.innerRoom upper q R ⊆ G.innerRoom upper q R' := by
  intro z hz
  rcases hz with ⟨hzPoly, hzLo, hzHi⟩
  exact ⟨residual_polygon_anchor_subset G hRR hzPoly, hzLo, hzHi⟩

private lemma residual_anchor_domains {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (upper : Bool) {q R R' : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) (hRR : R ≤ R')
    (z w : ℂ) (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (u : ℂ)
    (hz : z ∈ T.geometry.innerRoom upper q R)
    (hw : w ∈ additivePolygon T.geometry.factor T.geometry.slope
      T.geometry.obstacle T.geometry.tilt q R upper)
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      T.profileRadius T.parameterRadius R')
    (hu : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius) :
    ((z, w, a), u) ∈ additiveBParameterDomain T.geometry S T.profileRadius
      T.parameterRadius T.stateRadius upper q R ∧
    ((z, w, a), u) ∈ additiveBParameterDomain T.geometry S T.profileRadius
      T.parameterRadius T.stateRadius upper q R' := by
  have hRpos : 0 < R := by
    have hqpos : 0 < q := by linarith [T.geometry.threshold_large, hq]
    linarith
  have hz' : z ∈ T.geometry.innerRoom upper q R' :=
    residual_innerRoom_anchor_subset T.geometry hRR hz
  have hwR : w ∈ T.geometry.domain upper q R := Or.inl (Or.inl hw)
  have hw' : w ∈ T.geometry.domain upper q R' := by
    change w ∈ additiveExtendedPolygon T.geometry.factor T.geometry.slope
      T.geometry.obstacle T.geometry.tilt T.geometry.vertexRadius q R' upper
    exact Or.inl (Or.inl (residual_polygon_anchor_subset T.geometry hRR hw))
  have ha' : a ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      T.profileRadius T.parameterRadius R :=
    radialProfileBox_anchor_subset S.slow (complexify S.parameterCenter) hRpos hRR ha
  exact ⟨⟨hz, hwR, ha', hu⟩, ⟨hz', hw', ha, hu⟩⟩

private lemma realFastPolynomial_coeff_nonneg {n : ℕ} (N : ℕ)
    (c : (Fin n → ℕ) → ℝ) (hc : ∀ ν, 0 ≤ c ν) (m : Fin n →₀ ℕ) :
    0 ≤ (realFastPolynomial N c).coeff m := by
  classical
  rw [realFastPolynomial, MvPolynomial.coeff_sum]
  apply Finset.sum_nonneg
  intro ν hν
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact hc _
  · exact le_rfl

private lemma realPolynomial_coeff_mul_nonneg {n : ℕ}
    (P Q : MvPolynomial (Fin n) ℝ)
    (hP : ∀ m, 0 ≤ P.coeff m) (hQ : ∀ m, 0 ≤ Q.coeff m)
    (m : Fin n →₀ ℕ) : 0 ≤ (P * Q).coeff m := by
  classical
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun d _ => mul_nonneg (hP d.1) (hQ d.2)

private lemma realPolynomial_coeff_pow_nonneg {n : ℕ}
    (P : MvPolynomial (Fin n) ℝ) (hP : ∀ m, 0 ≤ P.coeff m) :
    ∀ k m, 0 ≤ (P ^ k).coeff m := by
  intro k
  induction k with
  | zero =>
      intro m
      simp only [pow_zero, MvPolynomial.coeff_one]
      split <;> simp
  | succ k ih =>
      intro m
      rw [pow_succ]
      exact realPolynomial_coeff_mul_nonneg _ _ ih hP m

private lemma realPolynomial_coeff_prod_nonneg {n ι : ℕ}
    (s : Finset (Fin ι)) (P : Fin ι → MvPolynomial (Fin n) ℝ)
    (hP : ∀ i ∈ s, ∀ m, 0 ≤ (P i).coeff m) (m : Fin n →₀ ℕ) :
    0 ≤ (∏ i ∈ s, P i).coeff m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
      simp only [Finset.prod_empty, MvPolynomial.coeff_one]
      split <;> simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact realPolynomial_coeff_mul_nonneg _ _
        (hP i (Finset.mem_insert_self i s))
        (fun m => ih (fun j hj => hP j (Finset.mem_insert_of_mem hj)) m) m

private lemma realPolynomial_coeff_eval₂_nonneg {n m : ℕ}
    (G : Fin m → MvPolynomial (Fin n) ℝ) (P : MvPolynomial (Fin m) ℝ)
    (hG : ∀ i a, 0 ≤ (G i).coeff a) (hP : ∀ a, 0 ≤ P.coeff a)
    (a : Fin n →₀ ℕ) :
    0 ≤ (MvPolynomial.eval₂Hom MvPolynomial.C G P).coeff a := by
  classical
  have hsum : (MvPolynomial.eval₂Hom MvPolynomial.C G P).coeff a =
      ∑ e ∈ P.support, P.coeff e * (∏ i ∈ e.support, G i ^ e i).coeff a := by
    have hpoly : MvPolynomial.eval₂Hom MvPolynomial.C G P =
        ∑ e ∈ P.support,
          MvPolynomial.eval₂Hom MvPolynomial.C G (MvPolynomial.monomial e (P.coeff e)) := by
      conv_lhs => rw [MvPolynomial.as_sum P]
      exact map_sum _ _ _
    rw [hpoly, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [MvPolynomial.eval₂Hom_monomial, MvPolynomial.coeff_C_mul, Finsupp.prod]
  rw [hsum]
  apply Finset.sum_nonneg
  intro e he
  exact mul_nonneg (hP e)
    (realPolynomial_coeff_prod_nonneg e.support (fun i => G i ^ e i)
      (fun i hi a => realPolynomial_coeff_pow_nonneg (G i) (hG i) (e i) a) a)

private lemma residualCompositionLinear_nonneg (S : AdditiveBSpec)
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ)
    (β δ : AdditiveFastIndex S → ℝ)
    (hF : ∀ α, 0 ≤ F α) (hβ : ∀ ν, 0 ≤ β ν) (hδ : ∀ ν, 0 ≤ δ ν)
    (μ : AdditiveFastIndex S) : 0 ≤ residualCompositionLinear S F β δ μ := by
  classical
  let n := S.left.count + S.right.count
  let N := additiveFastDegree μ
  let R : MvPolynomial (Fin (n + 1)) ℝ := realFastPolynomial N F
  let B : MvPolynomial (Fin n) ℝ := realFastPolynomial N β
  let D : MvPolynomial (Fin n) ℝ := realFastPolynomial N δ
  let G : Fin (n + 1) → MvPolynomial (Fin n) ℝ := fun i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else B
  have hR : ∀ a, 0 ≤ R.coeff a := by
    intro a
    exact realFastPolynomial_coeff_nonneg N F hF a
  have hB : ∀ a, 0 ≤ B.coeff a := by
    intro a
    exact realFastPolynomial_coeff_nonneg N β hβ a
  have hD : ∀ a, 0 ≤ D.coeff a := by
    intro a
    exact realFastPolynomial_coeff_nonneg N δ hδ a
  have hRderiv : ∀ a, 0 ≤ (MvPolynomial.pderiv (Fin.last n) R).coeff a := by
    intro a
    rw [MvPolynomial.coeff_pderiv]
    exact mul_nonneg (hR _) (by positivity)
  have hG : ∀ i a, 0 ≤ (G i).coeff a := by
    intro i a
    by_cases hi : i.val < n
    · simp only [G, dif_pos hi, MvPolynomial.coeff_X]
      split_ifs <;> norm_num
    · simpa [G, hi] using hB a
  have hcomp : ∀ a, 0 ≤
      (MvPolynomial.eval₂Hom MvPolynomial.C G (MvPolynomial.pderiv (Fin.last n) R)).coeff a :=
    fun a => realPolynomial_coeff_eval₂_nonneg G _ hG hRderiv a
  change 0 ≤
    ((MvPolynomial.eval₂Hom MvPolynomial.C G (MvPolynomial.pderiv (Fin.last n) R)) * D).coeff
      (Finsupp.equivFunOnFinite.symm μ)
  exact realPolynomial_coeff_mul_nonneg _ _ hcomp hD _

private lemma residualDriftMajorant_nonneg (S : AdditiveBSpec)
    (β βc : AdditiveFastIndex S → ℝ) (hβ : ∀ ν, 0 ≤ β ν)
    (hβc : ∀ ν, 0 ≤ βc ν) (μ : AdditiveFastIndex S) :
    0 ≤ residualDriftMajorant S β βc μ := by
  classical
  dsimp [residualDriftMajorant]
  exact realPolynomial_coeff_mul_nonneg _ _
    (realFastPolynomial_coeff_nonneg _ β hβ)
    (realFastPolynomial_coeff_nonneg _ βc hβc) _

open Classical in
private lemma residualDifferenceBound_eq (S : AdditiveBSpec)
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ)
    (J cauchy B0 β βc β' : AdditiveFastIndex S → ℝ)
    (μ : AdditiveFastIndex S) :
    residualDifferenceBound S F J cauchy B0 β βc β' μ =
      let δ : AdditiveFastIndex S → ℝ :=
        fun ν => if ν < μ then (residualDifferenceBound S F J cauchy B0 β βc β' ν).1 else 0
      let δc : AdditiveFastIndex S → ℝ :=
        fun ν => if ν < μ then (residualDifferenceBound S F J cauchy B0 β βc β' ν).2 else 0
      (if additiveImbalance S μ ≠ 0 then
        J μ * (B0 μ + residualCompositionLinear S F β δ μ +
          (cauchy μ * residualDriftMajorant S δ βc μ +
            residualDriftMajorant S β' δc μ)) else 0,
       if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
        residualCompositionLinear S F β δ μ else 0) := by
  classical
  rw [residualDifferenceBound, WellFounded.fix_eq]
  dsimp only
  simp only [dite_eq_ite]

private lemma residualDifferenceBound_nonneg (S : AdditiveBSpec)
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ)
    (J cauchy B0 β βc β' : AdditiveFastIndex S → ℝ)
    (hF : ∀ α, 0 ≤ F α) (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ)
    (hB0 : ∀ μ, 0 ≤ B0 μ) (hβ : ∀ μ, 0 ≤ β μ)
    (hβc : ∀ μ, 0 ≤ βc μ) (hβ' : ∀ μ, 0 ≤ β' μ)
    (μ : AdditiveFastIndex S) :
    0 ≤ (residualDifferenceBound S F J cauchy B0 β βc β' μ).1 ∧
      0 ≤ (residualDifferenceBound S F J cauchy B0 β βc β' μ).2 := by
  classical
  induction μ using (wellFounded_lt (α := AdditiveFastIndex S)).induction with
  | h μ ih =>
      let δ : AdditiveFastIndex S → ℝ := fun ν =>
        if ν < μ then (residualDifferenceBound S F J cauchy B0 β βc β' ν).1 else 0
      let δc : AdditiveFastIndex S → ℝ := fun ν =>
        if ν < μ then (residualDifferenceBound S F J cauchy B0 β βc β' ν).2 else 0
      have hδ : ∀ ν, 0 ≤ δ ν := by
        intro ν
        dsimp [δ]
        split_ifs with hν
        · exact (ih ν hν).1
        · exact le_rfl
      have hδc : ∀ ν, 0 ≤ δc ν := by
        intro ν
        dsimp [δc]
        split_ifs with hν
        · exact (ih ν hν).2
        · exact le_rfl
      have hcomp : 0 ≤ residualCompositionLinear S F β δ μ :=
        residualCompositionLinear_nonneg S F β δ hF hβ hδ μ
      have hdrift₁ : 0 ≤ residualDriftMajorant S δ βc μ :=
        residualDriftMajorant_nonneg S δ βc hδ hβc μ
      have hdrift₂ : 0 ≤ residualDriftMajorant S β' δc μ :=
        residualDriftMajorant_nonneg S β' δc hβ' hδc μ
      rw [residualDifferenceBound_eq S F J cauchy B0 β βc β' μ]
      dsimp
      constructor
      · by_cases hμ : additiveImbalance S μ ≠ 0
        · simp [hμ]
          have hcomp' : 0 ≤ residualCompositionLinear S F β
              (fun ν => if ν < μ then
                (residualDifferenceBound S F J cauchy B0 β βc β' ν).1 else 0) μ := by
            simpa [δ] using hcomp
          have hdrift₁' : 0 ≤ residualDriftMajorant S
              (fun ν => if ν < μ then
                (residualDifferenceBound S F J cauchy B0 β βc β' ν).1 else 0) βc μ := by
            simpa [δ] using hdrift₁
          have hdrift₂' : 0 ≤ residualDriftMajorant S β'
              (fun ν => if ν < μ then
                (residualDifferenceBound S F J cauchy B0 β βc β' ν).2 else 0) μ := by
            simpa [δc] using hdrift₂
          exact mul_nonneg (hJ μ) <| add_nonneg
            (add_nonneg (hB0 μ) hcomp')
            (add_nonneg (mul_nonneg (hc μ) hdrift₁') hdrift₂')
        · simp [hμ]
      · by_cases hμ : additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ
        · simp [hμ]
          simpa [δ] using hcomp
        · simp [hμ]

private lemma residualFieldMajorant_nonneg (S : AdditiveBSpec)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    0 ≤ residualFieldMajorant S α := by
  classical
  unfold residualFieldMajorant
  split_ifs
  · exact le_rfl
  · have hCpos : 0 < residualCauchyConstant S := by
      unfold residualCauchyConstant
      positivity
    have hP : 0 ≤ residualCauchyConstant S / S.profileRadius :=
      (div_pos hCpos S.profileRadius_positive).le
    have hU : 0 ≤ residualCauchyConstant S / S.stateRadius :=
      (div_pos hCpos S.stateRadius_positive).le
    have hFast : 0 ≤ (residualCauchyConstant S / S.profileRadius) ^
        (∑ i, α (Fin.castAdd 1 i)) := pow_nonneg hP _
    have hState : 0 ≤ (residualCauchyConstant S / S.stateRadius) ^
        α (Fin.last (S.left.count + S.right.count)) := pow_nonneg hU _
    exact mul_nonneg (mul_nonneg S.field.bound_positive.le hFast) hState

private lemma residualBarrierLoss_pos (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (W₀ : ℝ) (hW₀ : 1 ≤ W₀) (j : Fin (S.left.count + S.right.count)) :
    0 < residualBarrierLoss G S W₀ j := by
  unfold residualBarrierLoss
  apply Real.rpow_pos_of_pos
  apply div_pos
  · exact mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one hW₀)
  · exact G.obstacle_positive

private lemma residualBarrierFieldMajorant_nonneg (G : AdditiveLateralGeometry)
    (S : AdditiveBSpec) (W₀ : ℝ) (hW₀ : 1 ≤ W₀)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    0 ≤ residualBarrierFieldMajorant G S W₀ α := by
  unfold residualBarrierFieldMajorant
  apply mul_nonneg (residualFieldMajorant_nonneg S α)
  apply Finset.prod_nonneg
  intro j hj
  exact pow_nonneg (residualBarrierLoss_pos G S W₀ hW₀ j).le _

private lemma residualAnchorMajorant_nonneg {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ : ℝ) (hW₀ : 1 ≤ W₀)
    (μ : AdditiveFastIndex S) : 0 ≤ residualAnchorMajorant T W₀ μ := by
  classical
  unfold residualAnchorMajorant
  split_ifs with hμ
  · exact le_rfl
  · apply mul_nonneg (T.majorant_nonnegative _ _)
    apply Finset.prod_nonneg
    intro j hj
    exact pow_nonneg (residualBarrierLoss_pos T.geometry S W₀ hW₀ j).le _

private lemma residualAnchorDifferenceBound_nonneg {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ J₀ : ℝ) (side : Bool)
    (hW₀ : 1 ≤ W₀) (hJ₀ : 0 < J₀) (μ : AdditiveFastIndex S) :
    0 ≤ (residualAnchorDifferenceBound T W₀ J₀ side μ).1 ∧
      0 ≤ (residualAnchorDifferenceBound T W₀ J₀ side μ).2 := by
  have hF : ∀ α, 0 ≤ residualBarrierFieldMajorant T.geometry S W₀ α :=
    residualBarrierFieldMajorant_nonneg T.geometry S W₀ hW₀
  have hJ : ∀ ν, 0 ≤ (fun _ : AdditiveFastIndex S => J₀) ν := fun _ => hJ₀.le
  have hc : ∀ ν : AdditiveFastIndex S,
      0 ≤ residualReservoirCauchy T (residualSideDegree side ν) := by
    intro ν
    unfold residualReservoirCauchy
    exact div_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      T.stateRadius_positive.le
  have hB0 : ∀ ν : AdditiveFastIndex S,
      0 ≤ T.majorant (residualLeftPart ν) (residualRightPart ν) *
      ∏ j, residualBarrierLoss T.geometry S W₀ j ^ ν j := by
    intro ν
    apply mul_nonneg (T.majorant_nonnegative _ _)
    apply Finset.prod_nonneg
    intro j hj
    exact pow_nonneg (residualBarrierLoss_pos T.geometry S W₀ hW₀ j).le _
  have hβ : ∀ ν, 0 ≤ residualAnchorMajorant T W₀ ν :=
    residualAnchorMajorant_nonneg T W₀ hW₀
  have hβc : ∀ ν, 0 ≤ residualAnchorMajorant T W₀ ν := hβ
  have hβ' : ∀ ν, 0 ≤ 4 / T.stateRadius * residualAnchorMajorant T W₀ ν := by
    intro ν
    exact mul_nonneg (div_nonneg (by norm_num) T.stateRadius_positive.le) (hβ ν)
  unfold residualAnchorDifferenceBound
  exact residualDifferenceBound_nonneg S (residualBarrierFieldMajorant T.geometry S W₀)
    (fun _ => J₀) (fun ν => residualReservoirCauchy T (residualSideDegree side ν))
    (fun ν => T.majorant (residualLeftPart ν) (residualRightPart ν) *
      ∏ j, residualBarrierLoss T.geometry S W₀ j ^ ν j)
    (residualAnchorMajorant T W₀) (residualAnchorMajorant T W₀)
    (fun ν => 4 / T.stateRadius * residualAnchorMajorant T W₀ ν)
    hF hJ hc hB0 hβ hβc hβ' μ

private lemma residualLow_norm_lower_bound (G : AdditiveLateralGeometry)
    {upper : Bool} {q R : ℝ} (hq : G.threshold < q) {w : ℂ}
    (hw : w ∈ residualLowRegion G upper q R) :
    G.obstacle * q / 2 < ‖w‖ := by
  have hqpos : 0 < q := by linarith [G.threshold_large, hq]
  change w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∧ _ at hw
  rcases hw.1 with ⟨_, _, _, hobstacle⟩
  have horient : (if upper then w.im else -w.im) ≤ ‖w‖ := by
    cases upper
    · calc
        -w.im ≤ |-w.im| := le_abs_self _
        _ = |w.im| := by rw [abs_neg]
        _ ≤ ‖w‖ := Complex.abs_im_le_norm w
    · exact le_trans (le_abs_self w.im) (Complex.abs_im_le_norm w)
  have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have htilt : G.tilt * |w.re| ≤ G.tilt * ‖w‖ :=
    mul_le_mul_of_nonneg_left hre G.tilt_positive.le
  have hkey : G.obstacle * q < (G.tilt + 1) * ‖w‖ := by nlinarith
  have hcoef : G.tilt + 1 < 9 / 8 := by linarith [G.tilt_small]
  have hnormpos : 0 < ‖w‖ := by
    by_contra hn
    have hzero : ‖w‖ = 0 := le_antisymm (le_of_not_gt hn) (norm_nonneg _)
    rw [hzero] at hkey
    nlinarith [mul_pos G.obstacle_positive hqpos]
  nlinarith [mul_lt_mul_of_pos_right hcoef hnormpos,
    mul_pos G.obstacle_positive hqpos]

private lemma residualBarrierScale_inv_le_loss_of_norm (G : AdditiveLateralGeometry)
    (S : AdditiveBSpec) (W₀ : ℝ) (hW₀ : 1 ≤ W₀) {w : ℂ}
    (hobsHalf : G.obstacle / 2 < ‖w‖)
    (j : Fin (S.left.count + S.right.count)) :
    (residualBarrierScale S W₀ w j)⁻¹ ≤ residualBarrierLoss G S W₀ j := by
  have hnormpos : 0 < ‖w‖ := by
    have ho : 0 < G.obstacle := G.obstacle_positive
    nlinarith
  have hbase : 0 < max 1 (W₀ / ‖w‖) := by positivity
  have hbaseOne : 1 ≤ max 1 (W₀ / ‖w‖) := le_max_left _ _
  have hlossBase : 1 ≤ 2 * W₀ / G.obstacle := by
    have ho : 0 < G.obstacle := G.obstacle_positive
    have hoSmall : G.obstacle < 1 := by
      have ht : G.tilt < 1 / 8 := G.tilt_small
      nlinarith [G.obstacle_small]
    rw [le_div_iff₀ ho]
    nlinarith [hW₀]
  have hratio : W₀ / ‖w‖ ≤ 2 * W₀ / G.obstacle := by
    apply (div_le_div_iff₀ hnormpos G.obstacle_positive).2
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt hobsHalf)
      (show 0 ≤ 2 * W₀ by positivity)
    nlinarith
  have hbaseUpper : max 1 (W₀ / ‖w‖) ≤ 2 * W₀ / G.obstacle := max_le hlossBase hratio
  have hp : -residualPowerVector S j ≤ |residualPowerVector S j| := neg_le_abs _
  have hpow1 := Real.rpow_le_rpow_of_exponent_le hbaseOne hp
  have hpow2 : Real.rpow (max 1 (W₀ / ‖w‖)) |residualPowerVector S j| ≤
      Real.rpow (2 * W₀ / G.obstacle) |residualPowerVector S j| :=
    Real.rpow_le_rpow hbase.le hbaseUpper (abs_nonneg _)
  calc
    (residualBarrierScale S W₀ w j)⁻¹ =
        Real.rpow (max 1 (W₀ / ‖w‖)) (-residualPowerVector S j) := by
          dsimp [residualBarrierScale]
          rw [← Real.rpow_neg hbase.le]
    _ ≤ Real.rpow (max 1 (W₀ / ‖w‖)) |residualPowerVector S j| := hpow1
    _ ≤ residualBarrierLoss G S W₀ j := by
          simpa [residualBarrierLoss] using hpow2

private lemma residualBarrierScale_inv_le_loss (G : AdditiveLateralGeometry)
    (S : AdditiveBSpec) (W₀ : ℝ) (hW₀ : 1 ≤ W₀) {upper : Bool} {q R : ℝ}
    (hq : G.threshold < q) {w : ℂ} (hw : w ∈ residualLowRegion G upper q R)
    (j : Fin (S.left.count + S.right.count)) :
    (residualBarrierScale S W₀ w j)⁻¹ ≤ residualBarrierLoss G S W₀ j := by
  have hqone : 1 < q := lt_trans G.threshold_large hq
  have hnormLower := residualLow_norm_lower_bound G hq hw
  have hobsq : G.obstacle < G.obstacle * q := by
    simpa using mul_lt_mul_of_pos_left hqone G.obstacle_positive
  have hobsHalf : G.obstacle / 2 < ‖w‖ := by
    have hhalf : G.obstacle / 2 < G.obstacle * q / 2 := by linarith
    exact hhalf.trans hnormLower
  exact residualBarrierScale_inv_le_loss_of_norm G S W₀ hW₀ hobsHalf j

private lemma residualBarrierWeight_eq_product (S : AdditiveBSpec) (W₀ : ℝ)
    (w : ℂ) (μ : AdditiveFastIndex S) :
    (∏ j, residualBarrierScale S W₀ w j ^ μ j) =
      residualBarrierWeight W₀ (additiveFastPower S μ : ℝ) w := by
  let base := max 1 (W₀ / ‖w‖)
  have hbase : 0 ≤ base := by positivity
  have hbasePos : 0 < base := by positivity
  have hexp : (∑ j, residualPowerVector S j * (μ j : ℝ)) =
      (additiveFastPower S μ : ℝ) := by
    calc
      (∑ j, residualPowerVector S j * (μ j : ℝ)) =
          (∑ i : Fin S.left.count, (S.leftPower i : ℝ) *
            (μ (Fin.castAdd S.right.count i) : ℝ)) +
          ∑ i : Fin S.right.count, (S.rightPower i : ℝ) *
            (μ (Fin.natAdd S.left.count i) : ℝ) := by
        rw [Fin.sum_univ_add]
        simp [residualPowerVector, Fin.append_left, Fin.append_right]
      _ = (additiveFastPower S μ : ℝ) := by simp [additiveFastPower]
  calc
    (∏ j, residualBarrierScale S W₀ w j ^ μ j) =
        ∏ j, Real.rpow base (residualPowerVector S j * (μ j : ℝ)) := by
      apply Finset.prod_congr rfl
      intro j hj
      dsimp [residualBarrierScale, base]
      exact (Real.rpow_mul_natCast hbase _ _).symm
    _ = Real.rpow base (∑ j, residualPowerVector S j * (μ j : ℝ)) := by
      simpa using (Real.rpow_sum_of_pos hbasePos
        (fun j : Fin (S.left.count + S.right.count) =>
          residualPowerVector S j * (μ j : ℝ)) Finset.univ).symm
    _ = residualBarrierWeight W₀ (additiveFastPower S μ : ℝ) w := by
      rw [hexp]
      rfl

private lemma residual_additiveSlowWeight_last (S : SlowProfileList) :
    additiveSlowWeight S (Fin.last S.count) = -1 := by
  have hlast : Fin.last S.count = Fin.natAdd S.count (0 : Fin 1) := by
    ext
    simp
  dsimp [additiveSlowWeight]
  rw [hlast, Fin.append_right]

private lemma residual_lateralSlowProfiles_last (G : AdditiveLateralGeometry)
    (S : SlowProfileList) {p : ℕ} (upper : Bool) (q R : ℝ)
    (x : ℂ × ℂ × ComplexSpace (S.count + 1 + p)) :
    lateralSlowProfiles G S upper q R x (Fin.last S.count) =
      x.2.2 (Fin.castAdd p (Fin.last S.count)) *
        Complex.exp (-(G.logarithm upper q R x.2.1 - G.logarithm upper q R x.1)) := by
  dsimp [lateralSlowProfiles]
  rw [residual_additiveSlowWeight_last]
  have hneg : ¬((0 : ℚ) < -1) := by norm_num
  simp only [hneg, if_false]
  ring_nf

private lemma residual_lateralSlowProfiles_last_eq (G : AdditiveLateralGeometry)
    (S : SlowProfileList) {p : ℕ} (upper : Bool) (q R : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R)
    (x : ℂ × ℂ × ComplexSpace (S.count + 1 + p))
    (hz : x.1 ∈ G.innerRoom upper q R) (hw : x.2.1 ∈ G.domain upper q R) :
    lateralSlowProfiles G S upper q R x (Fin.last S.count) =
      x.2.2 (Fin.castAdd p (Fin.last S.count)) * x.1 / x.2.1 := by
  rw [residual_lateralSlowProfiles_last]
  have hzdom : x.1 ∈ G.domain upper q R := Or.inl (Or.inl hz.1)
  have hexpz := G.exponential upper q R x.1 hq hR hzdom
  have hexpw := G.exponential upper q R x.2.1 hq hR hw
  have hsub : -(G.logarithm upper q R x.2.1 - G.logarithm upper q R x.1) =
      G.logarithm upper q R x.1 - G.logarithm upper q R x.2.1 := by ring
  rw [hsub, Complex.exp_sub, hexpz, hexpw]
  ring

private lemma residualSideDegree_mono {S : AdditiveBSpec} (side : Bool)
    {ν μ : AdditiveFastIndex S} (hνμ : ν ≤ μ) :
    residualSideDegree side ν ≤ residualSideDegree side μ := by
  cases side
  · unfold residualSideDegree residualRightPart
    apply Finset.sum_le_sum
    intro j hj
    exact hνμ (Fin.natAdd S.left.count j)
  · unfold residualSideDegree residualLeftPart
    apply Finset.sum_le_sum
    intro i hi
    exact hνμ (Fin.castAdd S.right.count i)

private lemma residualReservoir_antitone {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) {k k' : ℕ} (hkk' : k ≤ k') :
    residualReservoir T k' ≤ residualReservoir T k := by
  unfold residualReservoir
  have hpow : (1 / 2 : ℝ) ^ k' ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hkk'
  have hr : 0 ≤ T.stateRadius / 4 := div_nonneg T.stateRadius_positive.le (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left
    (add_le_add_left hpow 1) hr
  simpa [add_comm] using hmul

private lemma residualReservoir_le_half {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (k : ℕ) :
    residualReservoir T k ≤ T.stateRadius / 2 := by
  unfold residualReservoir
  have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hr : 0 ≤ T.stateRadius / 4 := div_nonneg T.stateRadius_positive.le (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hpow 1) hr
  calc
    T.stateRadius / 4 * (1 + (1 / 2 : ℝ) ^ k) ≤ T.stateRadius / 4 * (1 + 1) := by
      simpa [add_comm] using hmul
    _ = T.stateRadius / 2 := by ring

private lemma residualReservoir_step_gap {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) {k : ℕ} (hk : 0 < k) :
    residualReservoir T (k - 1) - residualReservoir T k =
      T.stateRadius / 2 ^ (k + 2) := by
  have hsucc : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - 1) * (1 / 2 : ℝ) := by
    have hnat : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by omega))
    calc
      (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ ((k - 1) + 1) :=
        congrArg (fun d : ℕ => (1 / 2 : ℝ) ^ d) hnat.symm
      _ = (1 / 2 : ℝ) ^ (k - 1) * (1 / 2 : ℝ) := by rw [pow_succ]
  have hpow : (1 / 2 : ℝ) ^ (k - 1) = 1 / 2 ^ (k - 1) := by
    rw [div_pow]
    norm_num
  unfold residualReservoir
  rw [hsucc, hpow]
  field_simp
  have hnat : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by omega))
  have hpow2 : (2 : ℝ) ^ k = 2 ^ (k - 1) * 2 := by
    calc
      (2 : ℝ) ^ k = 2 ^ ((k - 1) + 1) :=
        congrArg (fun d : ℕ => (2 : ℝ) ^ d) hnat.symm
      _ = 2 ^ (k - 1) * 2 := by rw [pow_succ]
  have hpowkplus : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by
    rw [pow_add]
    norm_num
    ring
  rw [hpowkplus, hpow2]
  ring

private lemma residualSideDegree_add {S : AdditiveBSpec} (side : Bool)
    (ν ν' : AdditiveFastIndex S) :
    residualSideDegree side (ν + ν') = residualSideDegree side ν +
      residualSideDegree side ν' := by
  cases side <;> simp [residualSideDegree, residualLeftPart, residualRightPart,
    Finset.sum_add_distrib]

private lemma residualLeftDegree_pos_of_charge {S : AdditiveBSpec}
    (μ : AdditiveFastIndex S) (hcharge : 0 < additiveLeftCharge S μ) :
    0 < ∑ i, residualLeftPart μ i := by
  by_contra hnot
  have hzero : (∑ i, residualLeftPart μ i) = 0 := by omega
  have hparts : ∀ i, residualLeftPart μ i = 0 := by
    intro i
    have hle := Finset.single_le_sum (f := fun j => residualLeftPart μ j)
      (fun j hj => Nat.zero_le _) (Finset.mem_univ i)
    rw [hzero] at hle
    omega
  have hcharge0 : additiveLeftCharge S μ = 0 := by
    have hparts' : ∀ i, μ (Fin.castAdd S.right.count i) = 0 := by
      intro i
      exact hparts i
    unfold additiveLeftCharge
    simp [hparts']
  omega

private lemma residualRightDegree_pos_of_charge {S : AdditiveBSpec}
    (μ : AdditiveFastIndex S) (hcharge : 0 < additiveRightCharge S μ) :
    0 < ∑ i, residualRightPart μ i := by
  by_contra hnot
  have hzero : (∑ i, residualRightPart μ i) = 0 := by omega
  have hparts : ∀ i, residualRightPart μ i = 0 := by
    intro i
    have hle := Finset.single_le_sum (f := fun j => residualRightPart μ j)
      (fun j hj => Nat.zero_le _) (Finset.mem_univ i)
    rw [hzero] at hle
    omega
  have hcharge0 : additiveRightCharge S μ = 0 := by
    have hparts' : ∀ i, μ (Fin.natAdd S.left.count i) = 0 := by
      intro i
      exact hparts i
    unfold additiveRightCharge
    simp [hparts']
  omega

private lemma residualSideDegree_pos_of_drift {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (side : Bool) (upper : Bool) (q R : ℝ)
    (μ : AdditiveFastIndex S) (x : AdditiveBPoint S)
    (hC : T.driftCoefficient upper q R μ x ≠ 0) :
    0 < residualSideDegree side μ := by
  have hcharge := T.drift_positive_balanced_charge upper q R μ x hC
  cases side
  · unfold residualSideDegree
    have hright : 0 < additiveRightCharge S μ := by rw [← hcharge.2]; exact hcharge.1
    exact residualRightDegree_pos_of_charge μ hright
  · unfold residualSideDegree
    exact residualLeftDegree_pos_of_charge μ hcharge.1

private lemma norm_deriv_le_of_ball_gap {g : ℂ → ℂ} {center u : ℂ} {ρ R B : ℝ}
    (hρ : 0 < ρ) (hroom : dist u center + ρ < R)
    (hg : DifferentiableOn ℂ g (Metric.ball center R))
    (hB : ∀ v ∈ Metric.ball center R, ‖g v‖ ≤ B) :
    ‖deriv g u‖ ≤ B / ρ := by
  have hsub : Metric.closedBall u ρ ⊆ Metric.ball center R := by
    intro v hv
    apply Metric.mem_ball.mpr
    calc
      dist v center ≤ dist v u + dist u center := dist_triangle _ _ _
      _ ≤ ρ + dist u center := add_le_add (Metric.mem_closedBall.mp hv) le_rfl
      _ < R := by linarith
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
    (hg.diffContOnCl_ball hsub)
    (fun v hv => hB v (hsub (Metric.sphere_subset_closedBall hv)))

private lemma residualStartVertex_mem_domain (G : AdditiveLateralGeometry)
    {upper : Bool} {q R : ℝ} (hq : G.threshold < q) (hR : 4 * q < R)
    (Δ : ℤ) (hΔ : Δ ≠ 0) :
    residualStartVertex G R Δ ∈ G.domain upper q R := by
  have hleft : residualLeftVertex G R ∈ G.domain upper q R := by
    simp only [AdditiveLateralGeometry.domain, additiveExtendedPolygon]
    apply Or.inl
    apply Or.inr
    have hball : residualLeftVertex G R ∈
        Metric.ball (residualLeftVertex G R) G.vertexRadius :=
      Metric.mem_ball_self G.vertexRadius_positive
    simpa [residualLeftVertex] using hball
  have hright : residualRightVertex G R ∈ G.domain upper q R := by
    simp only [AdditiveLateralGeometry.domain, additiveExtendedPolygon]
    apply Or.inr
    have hball : residualRightVertex G R ∈
        Metric.ball (residualRightVertex G R) G.vertexRadius :=
      Metric.mem_ball_self G.vertexRadius_positive
    simpa [residualRightVertex] using hball
  by_cases hpos : 0 < Δ
  · simpa [residualStartVertex, hpos] using hleft
  · simpa [residualStartVertex, hpos] using hright

private lemma residualStartVertex_obstacle_half (G : AdditiveLateralGeometry)
    {upper : Bool} {q R : ℝ} (hq : G.threshold < q) (hR : 4 * q < R)
    (Δ : ℤ) : G.obstacle / 2 < ‖residualStartVertex G R Δ‖ := by
  have hqpos : 0 < q := by linarith [G.threshold_large, hq]
  have hqone : 1 < q := lt_trans G.threshold_large hq
  have hRpos : 0 < R := by linarith
  have hfac : 0 < G.factor := by linarith [G.factor_large]
  have hfr : 32 * q < G.factor * R := by
    have h1 : 8 * R < G.factor * R := mul_lt_mul_of_pos_right G.factor_large hRpos
    nlinarith
  have hobst : G.obstacle < 1 / 32 := by
    have ht : G.tilt < 1 / 8 := G.tilt_small
    nlinarith [G.obstacle_small]
  have hfrpos : 0 < G.factor * R := mul_pos hfac hRpos
  have hleftNorm : ‖residualLeftVertex G R‖ = G.factor * R := by
    rw [residualLeftVertex, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hfrpos]
  have hrightNorm : ‖residualRightVertex G R‖ = G.factor * R := by
    rw [residualRightVertex, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos hfac, abs_of_pos hRpos]
  have hvertexNorm : ‖residualStartVertex G R Δ‖ = G.factor * R := by
    by_cases hpos : 0 < Δ
    · simpa [residualStartVertex, hpos] using hleftNorm
    · simpa [residualStartVertex, hpos] using hrightNorm
  rw [hvertexNorm]
  nlinarith [hfr, hobst, hqone]

private lemma residualStartVertex_poly_of_lt (G : AdditiveLateralGeometry)
    {upper : Bool} {q R R' : ℝ} (hq : G.threshold < q) (hR : 4 * q < R)
    (hRR : R < R') (Δ : ℤ) :
    residualStartVertex G R Δ ∈
      additivePolygon G.factor G.slope G.obstacle G.tilt q R' upper := by
  have hqpos : 0 < q := by linarith [G.threshold_large, hq]
  have hRpos : 0 < R := by linarith
  have hfac : 0 < G.factor := by linarith [G.factor_large]
  have hslope : 0 < G.slope := by linarith [G.slope_large]
  have htilt : 0 < G.tilt := G.tilt_positive
  have hfr : 32 * q < G.factor * R := by
    have h1 : 8 * R < G.factor * R :=
      mul_lt_mul_of_pos_right G.factor_large hRpos
    nlinarith
  have hobs₁ : G.obstacle * q < (G.tilt / 4) * q :=
    mul_lt_mul_of_pos_right G.obstacle_small hqpos
  have hobs₂ : (G.tilt / 4) * q < G.tilt * (G.factor * R) := by
    have h32 : G.tilt * (32 * q) < G.tilt * (G.factor * R) :=
      mul_lt_mul_of_pos_left hfr htilt
    nlinarith [mul_pos htilt hqpos]
  have hobs : G.obstacle * q < G.tilt * (G.factor * R) := hobs₁.trans hobs₂
  change (if 0 < Δ then residualLeftVertex G R else residualRightVertex G R) ∈
    additivePolygon G.factor G.slope G.obstacle G.tilt q R' upper
  split_ifs with hpos
  ·
    have hleftPos : 0 < G.factor * R := mul_pos hfac hRpos
    change -G.factor * R' < (residualLeftVertex G R).re ∧
      (residualLeftVertex G R).re < G.factor * R' ∧
      |(residualLeftVertex G R).im| < G.slope * (G.factor * R' -
        |(residualLeftVertex G R).re|) ∧
      G.obstacle * q - G.tilt * |(residualLeftVertex G R).re| <
        (if upper then (residualLeftVertex G R).im else -(residualLeftVertex G R).im)
    simp only [residualLeftVertex, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, abs_neg, abs_of_pos hleftPos, abs_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [mul_lt_mul_of_pos_left hRR hfac]
    · nlinarith [hfac, hRpos, hRR]
    · have hwidth : 0 < G.factor * R' - G.factor * R := by
        calc G.factor * R' - G.factor * R = G.factor * (R' - R) := by ring
          _ > 0 := mul_pos hfac (sub_pos.mpr hRR)
      positivity
    · cases upper <;> simp <;> linarith [hobs]
  ·
    have hrightPos : 0 < G.factor * R := mul_pos hfac hRpos
    change -G.factor * R' < (residualRightVertex G R).re ∧
      (residualRightVertex G R).re < G.factor * R' ∧
      |(residualRightVertex G R).im| < G.slope * (G.factor * R' -
        |(residualRightVertex G R).re|) ∧
      G.obstacle * q - G.tilt * |(residualRightVertex G R).re| <
        (if upper then (residualRightVertex G R).im else -(residualRightVertex G R).im)
    simp only [residualRightVertex, Complex.ofReal_re, Complex.ofReal_im,
      abs_of_pos hrightPos, abs_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [hfac, hRpos, hRR]
    · nlinarith [mul_lt_mul_of_pos_left hRR hfac]
    · have hwidth : 0 < G.factor * R' - G.factor * R := by
        calc G.factor * R' - G.factor * R = G.factor * (R' - R) := by ring
          _ > 0 := mul_pos hfac (sub_pos.mpr hRR)
      positivity
    · cases upper <;> simp <;> linarith [hobs]

private lemma residualVertexDepth_nonneg (G : AdditiveLateralGeometry)
    {upper : Bool} {q R : ℝ} (hq : G.threshold < q) (hR : 4 * q < R)
    {w : ℂ} (hw : w ∈ residualLowRegion G upper q R) :
    0 ≤ residualVertexDepth G R w := by
  have hqpos : 0 < q := by linarith [G.threshold_large, hq]
  have hRpos : 0 < R := by linarith
  have hfactor : 0 < G.factor := by linarith [G.factor_large]
  have hwidth : 0 < G.factor * R := mul_pos hfactor hRpos
  change w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∧ _ at hw
  rcases hw.1 with ⟨hleft, hright, _, _⟩
  have habs : |w.re| < G.factor * R := abs_lt.mpr ⟨by linarith, by linarith⟩
  unfold residualVertexDepth
  linarith

private lemma residualBarrierScale_pos (S : AdditiveBSpec) (W₀ : ℝ) (w : ℂ)
    (j : Fin (S.left.count + S.right.count)) :
    0 < residualBarrierScale S W₀ w j := by
  unfold residualBarrierScale
  apply Real.rpow_pos_of_pos
  positivity

private lemma residual_anchor_field_barrier_bound {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ : ℝ) (hW₀ : 1 ≤ W₀)
    (upper : Bool) {q R R' : ℝ} (hq : T.geometry.threshold < q)
    (hR : 4 * q < R) (hRR : R ≤ R') (z w : ℂ)
    (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (u : ℂ)
    (hz : z ∈ T.geometry.innerRoom upper q R)
    (hw : w ∈ residualLowRegion T.geometry upper q R)
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      T.profileRadius T.parameterRadius R')
    (hu : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius / 2) :
    ∀ α : Fin (S.left.count + S.right.count + 1) → ℕ,
      ‖additiveBFieldTaylor T.geometry S upper q R ((z, w, a), u) α‖ *
        (∏ j, (residualBarrierScale S W₀ w j)⁻¹ ^ α (Fin.castSucc j)) ≤
          residualBarrierFieldMajorant T.geometry S W₀ α := by
  intro α
  let x : AdditiveBPoint S := ((z, w, a), u)
  have hu' : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius :=
    lt_of_lt_of_le hu (le_of_lt (half_lt_self T.stateRadius_positive))
  have hdom := residual_anchor_domains T upper hq hR hRR z w a u hz hw.1 ha hu'
  have hprof := T.profile_room upper q R x hq hR hdom.1
  have hprof' : ‖lateralSlowProfiles T.geometry S.slow upper q R x.1‖ < S.profileRadius :=
    hprof.trans_le (min_le_left _ _)
  have hbox : a ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      T.profileRadius T.parameterRadius R' := ha
  simp only [radialProfileBox, Set.mem_setOf_eq] at hbox
  have hη : ‖(fun i : Fin S.ordinaryDimension =>
      a (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le hbox.2 T.parameterRadius_small.le
  have hscale (j : Fin (S.left.count + S.right.count)) :
      (residualBarrierScale S W₀ w j)⁻¹ ≤
        residualBarrierLoss T.geometry S W₀ j :=
    residualBarrierScale_inv_le_loss T.geometry S W₀ hW₀ hq hw j
  have hscalePow (j : Fin (S.left.count + S.right.count)) :
      (residualBarrierScale S W₀ w j)⁻¹ ^ α (Fin.castSucc j) ≤
        residualBarrierLoss T.geometry S W₀ j ^ α (Fin.castSucc j) :=
    pow_le_pow_left₀
      (inv_nonneg.mpr (residualBarrierScale_pos S W₀ w j).le) (hscale j) _
  have hscaleProd :
      (∏ j, (residualBarrierScale S W₀ w j)⁻¹ ^ α (Fin.castSucc j)) ≤
        ∏ j, residualBarrierLoss T.geometry S W₀ j ^ α (Fin.castSucc j) := by
    apply Finset.prod_le_prod₀
    · intro j hj
      exact pow_nonneg (inv_nonneg.mpr (residualBarrierScale_pos S W₀ w j).le) _
    · intro j hj
      exact hscalePow j
  have hTstate : T.stateRadius ≤ S.stateRadius :=
    T.stateRadius_small.le.trans (by linarith [S.stateRadius_positive])
  have huS : ‖x.2 - (S.stateCenter : ℂ)‖ < S.stateRadius / 2 := by
    change ‖u - (S.stateCenter : ℂ)‖ < S.stateRadius / 2
    exact lt_of_lt_of_le hu (div_le_div_of_nonneg_right hTstate (by norm_num))
  by_cases hfast : ∃ j, α (Fin.castSucc j) ≠ 0
  · have hTaylor := norm_additiveBFieldTaylor_le T.geometry S upper q R x hprof' huS hη α hfast
    calc
      ‖additiveBFieldTaylor T.geometry S upper q R x α‖ *
          (∏ j, (residualBarrierScale S W₀ w j)⁻¹ ^ α (Fin.castSucc j))
          ≤ residualFieldMajorant S α *
            (∏ j, (residualBarrierScale S W₀ w j)⁻¹ ^ α (Fin.castSucc j)) :=
              mul_le_mul_of_nonneg_right hTaylor
                (Finset.prod_nonneg fun j hj =>
                  pow_nonneg (inv_nonneg.mpr (residualBarrierScale_pos S W₀ w j).le) _)
      _ ≤ residualFieldMajorant S α *
            ∏ j, residualBarrierLoss T.geometry S W₀ j ^ α (Fin.castSucc j) :=
              mul_le_mul_of_nonneg_left hscaleProd
                (residualFieldMajorant_nonneg S α)
      _ = residualBarrierFieldMajorant T.geometry S W₀ α := rfl
  · have hpure : ∀ j, α (Fin.castSucc j) = 0 := by
      intro j
      by_contra hj
      exact hfast ⟨j, hj⟩
    have hTaylor : additiveBFieldTaylor T.geometry S upper q R x α = 0 :=
      additiveBFieldTaylor_pure_increment S T.geometry T.profileRadius T.parameterRadius
        T.stateRadius upper q R hq hR T.profile_room T.parameterRadius_small.le
        hTstate x hdom.1 α hpure
    have hpure' : ∀ j, α (Fin.castAdd 1 j) = 0 := by
      intro j
      change α (Fin.castSucc j) = 0
      exact hpure j
    have hFzero : residualBarrierFieldMajorant T.geometry S W₀ α = 0 := by
      simp [residualBarrierFieldMajorant, residualFieldMajorant, hpure']
    simpa [x, hTaylor, hFzero]

private lemma residual_transform_lateral_slice_analyticAt {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (upper : Bool) (q R : ℝ)
    (μ : AdditiveFastIndex S) (hq : T.geometry.threshold < q) (hR : 4 * q < R)
    (z w : ℂ) (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (u : ℂ)
    (hx : ((z, w, a), u) ∈ additiveBParameterDomain T.geometry S
      T.profileRadius T.parameterRadius T.stateRadius upper q R) :
    AnalyticAt ℂ (fun σ => T.transformCoefficient upper q R μ ((z, σ, a), u)) w := by
  have hslice : AnalyticAt ℂ (fun σ : ℂ => ((z, σ, a), u)) w :=
    ((analyticAt_const.prod (analyticAt_id.prod analyticAt_const)).prod analyticAt_const)
  exact AnalyticAt.comp_of_eq
    (T.transform_analytic upper q R μ hq hR ((z, w, a), u) hx) hslice rfl

private lemma residual_transform_state_slice_analyticAt {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (upper : Bool) (q R : ℝ)
    (μ : AdditiveFastIndex S) (z w : ℂ)
    (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (u : ℂ)
    (hq : T.geometry.threshold < q) (hR : 4 * q < R)
    (hx : ((z, w, a), u) ∈ additiveBParameterDomain T.geometry S
      T.profileRadius T.parameterRadius T.stateRadius upper q R) :
    AnalyticAt ℂ (fun v => T.transformCoefficient upper q R μ ((z, w, a), v)) u := by
  have hslice : AnalyticAt ℂ (fun v : ℂ => ((z, w, a), v)) u :=
    analyticAt_const.prod analyticAt_id
  exact AnalyticAt.comp_of_eq
    (T.transform_analytic upper q R μ hq hR ((z, w, a), u) hx) hslice rfl

private lemma residual_index_append_parts {S : AdditiveBSpec} (μ : AdditiveFastIndex S) :
    Fin.append (residualLeftPart μ) (residualRightPart μ) = μ := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    rfl

private lemma residual_transform_state_derivative_bound {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ : ℝ) (hW₀ : 1 ≤ W₀)
    (upper : Bool) {q R R' : ℝ} (hq : T.geometry.threshold < q)
    (hR : 4 * q < R) (hRR : R ≤ R') (z w : ℂ)
    (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (u : ℂ)
    (hz : z ∈ T.geometry.innerRoom upper q R)
    (hw : w ∈ residualLowRegion T.geometry upper q R)
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      T.profileRadius T.parameterRadius R')
    (hu : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius / 2)
    (μ : AdditiveFastIndex S)
    (hcontrol : μ = 0 ∨ T.majorant (residualLeftPart μ) (residualRightPart μ) ≤
      residualAnchorMajorant T W₀ μ *
        (∏ j, residualBarrierScale S W₀ w j ^ μ j)) :
    ‖deriv (fun v => T.transformCoefficient upper q R' μ ((z, w, a), v)) u‖ ≤
      4 / T.stateRadius * residualAnchorMajorant T W₀ μ *
        (∏ j, residualBarrierScale S W₀ w j ^ μ j) := by
  let β := residualAnchorMajorant T W₀
  let P : ℝ := ∏ j, residualBarrierScale S W₀ w j ^ μ j
  by_cases hμ : μ = 0
  · have hfun : (fun v => T.transformCoefficient upper q R' μ ((z, w, a), v)) =
        fun _ => 0 := by
      funext v
      subst μ
      exact T.transform_constant_zero upper q R' ((z, w, a), v)
    rw [hfun, deriv_const]
    simp [hμ, β, P, residualAnchorMajorant]
  · let center : ℂ := S.stateCenter
    let g : ℂ → ℂ := fun v => T.transformCoefficient upper q R' μ ((z, w, a), v)
    have hqone : 1 < q := lt_trans T.geometry.threshold_large hq
    have hqpos : 0 < q := by linarith
    have hRpos : 0 < R := by linarith
    have hR' : 4 * q < R' := lt_of_lt_of_le hR hRR
    have hcontrol : T.majorant (residualLeftPart μ) (residualRightPart μ) ≤ β μ * P :=
      hcontrol.resolve_left hμ
    have hdomain {v : ℂ} (hv : ‖v - center‖ < T.stateRadius) :
        ((z, w, a), v) ∈ additiveBParameterDomain T.geometry S T.profileRadius
          T.parameterRadius T.stateRadius upper q R' := by
      exact (residual_anchor_domains T upper hq hR hRR z w a v hz hw.1 ha hv).2
    have hdiff : DifferentiableOn ℂ g (Metric.ball center T.stateRadius) := by
      intro v hv
      have hvnorm : ‖v - center‖ < T.stateRadius := by
        simpa [Metric.mem_ball, dist_eq_norm, center] using hv
      have hanal := residual_transform_state_slice_analyticAt T upper q R' μ z w a v hq hR'
        (hdomain hvnorm)
      exact hanal.differentiableAt.differentiableWithinAt
    have hbound : ∀ v ∈ Metric.ball center T.stateRadius, ‖g v‖ ≤ β μ * P := by
      intro v hv
      have hvnorm : ‖v - center‖ < T.stateRadius := by
        simpa [Metric.mem_ball, dist_eq_norm, center] using hv
      have hx := hdomain hvnorm
      have hmaj := T.majorizes upper q R' (residualLeftPart μ) (residualRightPart μ)
        ((z, w, a), v) hq hR' hx
      have hidx := residual_index_append_parts μ
      have hmajμ : ‖T.transformCoefficient upper q R' μ ((z, w, a), v)‖ +
          ‖T.driftCoefficient upper q R' μ ((z, w, a), v)‖ ≤
            T.majorant (residualLeftPart μ) (residualRightPart μ) := by
        simpa only [hidx] using hmaj
      have hcoeff : ‖T.transformCoefficient upper q R' μ ((z, w, a), v)‖ ≤
          T.majorant (residualLeftPart μ) (residualRightPart μ) := by
        simpa only [hidx] using (le_add_of_nonneg_right
          (norm_nonneg (T.driftCoefficient upper q R' μ ((z, w, a), v)))).trans hmajμ
      exact hcoeff.trans hcontrol
    have hroom : dist u center + T.stateRadius / 4 < T.stateRadius := by
      rw [dist_eq_norm]
      have hr : 0 < T.stateRadius := T.stateRadius_positive
      linarith
    have hcauchy := norm_deriv_le_of_ball_gap
      (div_pos T.stateRadius_positive (by norm_num)) hroom hdiff hbound
    have hdiv : (β μ * P) / (T.stateRadius / 4) =
        4 / T.stateRadius * β μ * P := by
      have hr : T.stateRadius ≠ 0 := ne_of_gt T.stateRadius_positive
      field_simp [hr]
      <;> ring
    have hbound' : ‖deriv g u‖ ≤ 4 / T.stateRadius * β μ * P := by
      calc
        ‖deriv g u‖ ≤ (β μ * P) / (T.stateRadius / 4) := hcauchy
        _ = 4 / T.stateRadius * β μ * P := hdiv
    simpa [g, β, P, center] using hbound'

private lemma residual_anchor_majorant_controls_of_norm {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ : ℝ) (hW₀ : 1 ≤ W₀)
    (w : ℂ) (hobsHalf : T.geometry.obstacle / 2 < ‖w‖)
    (μ : AdditiveFastIndex S) (hμ : μ ≠ 0) :
    T.majorant (residualLeftPart μ) (residualRightPart μ) ≤
      residualAnchorMajorant T W₀ μ *
        ∏ j, residualBarrierScale S W₀ w j ^ μ j := by
  have hunit : ∀ j : Fin (S.left.count + S.right.count),
      1 ≤ residualBarrierLoss T.geometry S W₀ j * residualBarrierScale S W₀ w j := by
    intro j
    have hinv := residualBarrierScale_inv_le_loss_of_norm T.geometry S W₀ hW₀ hobsHalf j
    have hspos := residualBarrierScale_pos S W₀ w j
    have hmul := mul_le_mul_of_nonneg_left hinv hspos.le
    have hcancel : residualBarrierScale S W₀ w j *
        (residualBarrierScale S W₀ w j)⁻¹ = 1 := mul_inv_cancel₀ hspos.ne'
    calc
      1 = residualBarrierScale S W₀ w j *
          (residualBarrierScale S W₀ w j)⁻¹ := hcancel.symm
      _ ≤ residualBarrierScale S W₀ w j * residualBarrierLoss T.geometry S W₀ j := by
        simpa [mul_comm] using hmul
      _ = residualBarrierLoss T.geometry S W₀ j * residualBarrierScale S W₀ w j := by ring
  have hprod : 1 ≤
      ∏ j, (residualBarrierLoss T.geometry S W₀ j * residualBarrierScale S W₀ w j) ^ μ j :=
    Finset.one_le_prod₀ fun j hj => one_le_pow₀ (hunit j)
  have hfactor :
      (∏ j, residualBarrierLoss T.geometry S W₀ j ^ μ j) *
        (∏ j, residualBarrierScale S W₀ w j ^ μ j) =
      ∏ j, (residualBarrierLoss T.geometry S W₀ j * residualBarrierScale S W₀ w j) ^ μ j := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [← mul_pow]
  have hmajNonneg : 0 ≤ T.majorant (residualLeftPart μ) (residualRightPart μ) :=
    T.majorant_nonnegative _ _
  unfold residualAnchorMajorant
  rw [if_neg hμ]
  calc
    T.majorant (residualLeftPart μ) (residualRightPart μ) =
        T.majorant (residualLeftPart μ) (residualRightPart μ) * 1 := by ring
    _ ≤ T.majorant (residualLeftPart μ) (residualRightPart μ) *
        (∏ j, (residualBarrierLoss T.geometry S W₀ j * residualBarrierScale S W₀ w j) ^ μ j) :=
          mul_le_mul_of_nonneg_left hprod hmajNonneg
    _ = (T.majorant (residualLeftPart μ) (residualRightPart μ) *
          ∏ j, residualBarrierLoss T.geometry S W₀ j ^ μ j) *
          (∏ j, residualBarrierScale S W₀ w j ^ μ j) := by rw [← hfactor]; ring

private lemma residual_anchor_majorant_controls {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ : ℝ) (hW₀ : 1 ≤ W₀)
    (upper : Bool) {q R : ℝ} (hq : T.geometry.threshold < q)
    {w : ℂ}
    (hw : w ∈ residualLowRegion T.geometry upper q R)
    (μ : AdditiveFastIndex S) (hμ : μ ≠ 0) :
    T.majorant (residualLeftPart μ) (residualRightPart μ) ≤
      residualAnchorMajorant T W₀ μ *
        ∏ j, residualBarrierScale S W₀ w j ^ μ j := by
  have hqone : 1 < q := lt_trans T.geometry.threshold_large hq
  have hnormLower := residualLow_norm_lower_bound T.geometry hq hw
  have hobsq : T.geometry.obstacle < T.geometry.obstacle * q := by
    simpa using mul_lt_mul_of_pos_left hqone T.geometry.obstacle_positive
  have hhalf : T.geometry.obstacle / 2 < T.geometry.obstacle * q / 2 := by linarith
  have hobsHalf : T.geometry.obstacle / 2 < ‖w‖ := hhalf.trans hnormLower
  exact residual_anchor_majorant_controls_of_norm T W₀ hW₀ w hobsHalf μ hμ

private lemma residual_anchor_coefficients_majorized {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ : ℝ) (hW₀ : 1 ≤ W₀)
    (upper : Bool) {q R R' : ℝ} (hq : T.geometry.threshold < q)
    (hR : 4 * q < R) (hRR : R ≤ R') (z w : ℂ)
    (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (u : ℂ)
    (hz : z ∈ T.geometry.innerRoom upper q R)
    (hw : w ∈ residualLowRegion T.geometry upper q R)
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      T.profileRadius T.parameterRadius R')
    (hu : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius) :
    ∀ μ : AdditiveFastIndex S,
      let P := ∏ j, residualBarrierScale S W₀ w j ^ μ j
      ‖T.transformCoefficient upper q R μ ((z, w, a), u)‖ ≤
        residualAnchorMajorant T W₀ μ * P ∧
      ‖T.driftCoefficient upper q R μ ((z, w, a), u)‖ ≤
        residualAnchorMajorant T W₀ μ * P ∧
      ‖T.transformCoefficient upper q R' μ ((z, w, a), u)‖ ≤
        residualAnchorMajorant T W₀ μ * P ∧
      ‖T.driftCoefficient upper q R' μ ((z, w, a), u)‖ ≤
        residualAnchorMajorant T W₀ μ * P := by
  intro μ P
  let x : AdditiveBPoint S := ((z, w, a), u)
  have hdom := residual_anchor_domains T upper hq hR hRR z w a u hz hw.1 ha hu
  have hR' : 4 * q < R' := lt_of_lt_of_le hR hRR
  have hmajorR := T.majorizes upper q R (residualLeftPart μ) (residualRightPart μ) x hq hR hdom.1
  have hmajorR' := T.majorizes upper q R' (residualLeftPart μ) (residualRightPart μ) x hq hR' hdom.2
  have hidx : Fin.append (residualLeftPart μ) (residualRightPart μ) = μ := by
    ext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      rfl
    · rw [Fin.append_right]
      rfl
  have hmajorRμ :
      ‖T.transformCoefficient upper q R μ x‖ + ‖T.driftCoefficient upper q R μ x‖ ≤
        T.majorant (residualLeftPart μ) (residualRightPart μ) := by
    simpa only [hidx] using hmajorR
  have hmajorR'μ :
      ‖T.transformCoefficient upper q R' μ x‖ + ‖T.driftCoefficient upper q R' μ x‖ ≤
        T.majorant (residualLeftPart μ) (residualRightPart μ) := by
    simpa only [hidx] using hmajorR'
  have htR : ‖T.transformCoefficient upper q R μ x‖ ≤
      T.majorant (residualLeftPart μ) (residualRightPart μ) := by
    have hc : 0 ≤ ‖T.driftCoefficient upper q R μ x‖ := norm_nonneg _
    linarith [hmajorRμ]
  have hC_R : ‖T.driftCoefficient upper q R μ x‖ ≤
      T.majorant (residualLeftPart μ) (residualRightPart μ) := by
    have ht : 0 ≤ ‖T.transformCoefficient upper q R μ x‖ := norm_nonneg _
    linarith [hmajorRμ]
  have htR' : ‖T.transformCoefficient upper q R' μ x‖ ≤
      T.majorant (residualLeftPart μ) (residualRightPart μ) := by
    have hc : 0 ≤ ‖T.driftCoefficient upper q R' μ x‖ := norm_nonneg _
    linarith [hmajorR'μ]
  have hC_R' : ‖T.driftCoefficient upper q R' μ x‖ ≤
      T.majorant (residualLeftPart μ) (residualRightPart μ) := by
    have ht : 0 ≤ ‖T.transformCoefficient upper q R' μ x‖ := norm_nonneg _
    linarith [hmajorR'μ]
  by_cases hμ : μ = 0
  · subst μ
    have hleft0 : additiveLeftCharge S 0 = 0 := by simp [additiveLeftCharge]
    have ht0R : T.transformCoefficient upper q R 0 x = 0 :=
      T.transform_constant_zero upper q R x
    have hC0R : T.driftCoefficient upper q R 0 x = 0 :=
      T.drift_support upper q R 0 x (Or.inl hleft0)
    have ht0R' : T.transformCoefficient upper q R' 0 x = 0 :=
      T.transform_constant_zero upper q R' x
    have hC0R' : T.driftCoefficient upper q R' 0 x = 0 :=
      T.drift_support upper q R' 0 x (Or.inl hleft0)
    simp [x, residualAnchorMajorant, ht0R, hC0R, ht0R', hC0R']
  · have hcontrol := residual_anchor_majorant_controls T W₀ hW₀ upper hq hw μ hμ
    exact ⟨(htR.trans hcontrol), (hC_R.trans hcontrol),
      (htR'.trans hcontrol), (hC_R'.trans hcontrol)⟩

private lemma realFastPolynomial_scale {n : ℕ} (N : ℕ) (c : ℝ)
    (δ : (Fin n → ℕ) → ℝ) :
    realFastPolynomial N (fun ν => c * δ ν) =
      MvPolynomial.C c * realFastPolynomial N δ := by
  classical
  dsimp [realFastPolynomial]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [MvPolynomial.C_mul_monomial]

private lemma residualCompositionLinear_scale {S : AdditiveBSpec}
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ)
    (β δ : AdditiveFastIndex S → ℝ) (c : ℝ) (μ : AdditiveFastIndex S) :
    residualCompositionLinear S F β (fun ν => c * δ ν) μ =
      c * residualCompositionLinear S F β δ μ := by
  classical
  let n := S.left.count + S.right.count
  let N := additiveFastDegree μ
  let A := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i : Fin (n + 1) =>
      if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else realFastPolynomial N β)
    (MvPolynomial.pderiv (Fin.last n) (realFastPolynomial N F))
  let D := realFastPolynomial N δ
  change (A * realFastPolynomial N (fun ν => c * δ ν)).coeff
      (Finsupp.equivFunOnFinite.symm μ) =
    c * (A * D).coeff (Finsupp.equivFunOnFinite.symm μ)
  rw [realFastPolynomial_scale N c δ]
  have hpoly : A * (MvPolynomial.C c * D) = MvPolynomial.C c * (A * D) := by ring
  rw [hpoly, MvPolynomial.coeff_C_mul]

private lemma residualDriftMajorant_scale_left {S : AdditiveBSpec}
    (β βc : AdditiveFastIndex S → ℝ) (c : ℝ) (μ : AdditiveFastIndex S) :
    residualDriftMajorant S (fun ν => c * β ν) βc μ =
      c * residualDriftMajorant S β βc μ := by
  let N := additiveFastDegree μ
  let A := realFastPolynomial N β
  let B := realFastPolynomial N βc
  change (realFastPolynomial N (fun ν => c * β ν) * B).coeff
      (Finsupp.equivFunOnFinite.symm μ) = c * (A * B).coeff
      (Finsupp.equivFunOnFinite.symm μ)
  rw [realFastPolynomial_scale N c β]
  have hpoly : (MvPolynomial.C c * A) * B = MvPolynomial.C c * (A * B) := by ring
  rw [hpoly, MvPolynomial.coeff_C_mul]

private lemma residualDriftMajorant_scale_right {S : AdditiveBSpec}
    (β βc : AdditiveFastIndex S → ℝ) (c : ℝ) (μ : AdditiveFastIndex S) :
    residualDriftMajorant S β (fun ν => c * βc ν) μ =
      c * residualDriftMajorant S β βc μ := by
  let N := additiveFastDegree μ
  let A := realFastPolynomial N β
  let B := realFastPolynomial N βc
  change (A * realFastPolynomial N (fun ν => c * βc ν)).coeff
      (Finsupp.equivFunOnFinite.symm μ) = c * (A * B).coeff
      (Finsupp.equivFunOnFinite.symm μ)
  rw [realFastPolynomial_scale N c βc]
  have hpoly : A * (MvPolynomial.C c * B) = MvPolynomial.C c * (A * B) := by ring
  rw [hpoly, MvPolynomial.coeff_C_mul]

private lemma residualBarrierProduct_add {S : AdditiveBSpec}
    (W₀ : ℝ) (w : ℂ) (ν ν' : AdditiveFastIndex S) :
    (∏ j, residualBarrierScale S W₀ w j ^ (ν + ν') j) =
      (∏ j, residualBarrierScale S W₀ w j ^ ν j) *
        (∏ j, residualBarrierScale S W₀ w j ^ ν' j) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp [Finsupp.add_apply, pow_add]

open Classical in
private lemma residualAnchorDifferenceBound_balanced_snd {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ J₀ : ℝ) (side : Bool)
    (μ : AdditiveFastIndex S) (hbal : additiveImbalance S μ = 0)
    (hcharge : 0 < additiveLeftCharge S μ) :
    (residualAnchorDifferenceBound T W₀ J₀ side μ).2 =
      residualCompositionLinear S (residualBarrierFieldMajorant T.geometry S W₀)
        (residualAnchorMajorant T W₀)
        (fun ν => if ν < μ then
          (residualAnchorDifferenceBound T W₀ J₀ side ν).1 else 0) μ := by
  classical
  unfold residualAnchorDifferenceBound
  rw [residualDifferenceBound_eq]
  simp [hbal, hcharge, residualAnchorDifferenceBound]

open Classical in
private lemma residualAnchorDifferenceBound_fst_imbalanced {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ J₀ : ℝ) (side : Bool)
    (μ : AdditiveFastIndex S) (hΔ : additiveImbalance S μ ≠ 0) :
    (residualAnchorDifferenceBound T W₀ J₀ side μ).1 =
      J₀ * (T.majorant (residualLeftPart μ) (residualRightPart μ) *
          ∏ j, residualBarrierLoss T.geometry S W₀ j ^ μ j +
        residualCompositionLinear S (residualBarrierFieldMajorant T.geometry S W₀)
          (residualAnchorMajorant T W₀)
          (fun ν => if ν < μ then
            (residualAnchorDifferenceBound T W₀ J₀ side ν).1 else 0) μ +
        (residualReservoirCauchy T (residualSideDegree side μ) *
            residualDriftMajorant S
              (fun ν => if ν < μ then
                (residualAnchorDifferenceBound T W₀ J₀ side ν).1 else 0)
              (residualAnchorMajorant T W₀) μ +
          residualDriftMajorant S (fun ν =>
            4 / T.stateRadius * residualAnchorMajorant T W₀ ν)
            (fun ν => if ν < μ then
              (residualAnchorDifferenceBound T W₀ J₀ side ν).2 else 0) μ)) := by
  classical
  have hrec := residualDifferenceBound_eq S
    (residualBarrierFieldMajorant T.geometry S W₀) (fun _ => J₀)
    (fun ν => residualReservoirCauchy T (residualSideDegree side ν))
    (fun ν => T.majorant (residualLeftPart ν) (residualRightPart ν) *
      ∏ j, residualBarrierLoss T.geometry S W₀ j ^ ν j)
    (residualAnchorMajorant T W₀) (residualAnchorMajorant T W₀)
    (fun ν => 4 / T.stateRadius * residualAnchorMajorant T W₀ ν) μ
  have hfst := congrArg Prod.fst hrec
  simpa [residualAnchorDifferenceBound, hΔ] using hfst

private lemma realPolynomial_coeff_mul_mono {n : ℕ}
    (P P' Q Q' : MvPolynomial (Fin n) ℝ)
    (hP : ∀ a, 0 ≤ P.coeff a) (hPP' : ∀ a, P.coeff a ≤ P'.coeff a)
    (hQ : ∀ a, 0 ≤ Q.coeff a) (hQQ' : ∀ a, Q.coeff a ≤ Q'.coeff a)
    (a : Fin n →₀ ℕ) : (P * Q).coeff a ≤ (P' * Q').coeff a := by
  classical
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  apply Finset.sum_le_sum
  intro d hd
  exact mul_le_mul (hPP' d.1) (hQQ' d.2) (hQ d.2)
    (le_trans (hP d.1) (hPP' d.1))

private lemma realPolynomial_coeff_pow_mono {n : ℕ}
    (P P' : MvPolynomial (Fin n) ℝ)
    (hP : ∀ a, 0 ≤ P.coeff a) (hPP' : ∀ a, P.coeff a ≤ P'.coeff a)
    (k : ℕ) (a : Fin n →₀ ℕ) : (P ^ k).coeff a ≤ (P' ^ k).coeff a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      apply Finset.sum_le_sum
      intro d hd
      have hPk : 0 ≤ (P ^ k).coeff d.1 := realPolynomial_coeff_pow_nonneg P hP k d.1
      have hP'k : 0 ≤ (P' ^ k).coeff d.1 := hPk.trans (ih d.1)
      exact mul_le_mul (ih d.1) (hPP' d.2) (hP d.2) hP'k

private lemma realPolynomial_coeff_prod_mono {n ι : ℕ}
    (s : Finset (Fin ι)) (P Q : Fin ι → MvPolynomial (Fin n) ℝ)
    (hP : ∀ i ∈ s, ∀ a, 0 ≤ (P i).coeff a)
    (hPQ : ∀ i ∈ s, ∀ a, (P i).coeff a ≤ (Q i).coeff a)
    (a : Fin n →₀ ℕ) :
    (∏ i ∈ s, P i).coeff a ≤ (∏ i ∈ s, Q i).coeff a := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      apply realPolynomial_coeff_mul_mono
      · exact hP i (Finset.mem_insert_self i s)
      · exact hPQ i (Finset.mem_insert_self i s)
      · intro a
        exact realPolynomial_coeff_prod_nonneg s P
          (fun j hj => hP j (Finset.mem_insert_of_mem hj)) a
      · intro a
        exact ih
          (fun j hj => hP j (Finset.mem_insert_of_mem hj))
          (fun j hj => hPQ j (Finset.mem_insert_of_mem hj)) a

private lemma realPolynomial_coeff_eval₂Hom_eq_sum {n m : ℕ}
    (G : Fin m → MvPolynomial (Fin n) ℝ) (P : MvPolynomial (Fin m) ℝ)
    (a : Fin n →₀ ℕ) :
    (MvPolynomial.eval₂Hom MvPolynomial.C G P).coeff a =
      ∑ e ∈ P.support, P.coeff e * (∏ i ∈ e.support, G i ^ e i).coeff a := by
  classical
  have hpoly : MvPolynomial.eval₂Hom MvPolynomial.C G P =
      ∑ e ∈ P.support,
        MvPolynomial.eval₂Hom MvPolynomial.C G (MvPolynomial.monomial e (P.coeff e)) := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    exact map_sum _ _ _
  rw [hpoly, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [MvPolynomial.eval₂Hom_monomial, MvPolynomial.coeff_C_mul, Finsupp.prod]

private lemma realPolynomial_coeff_eval₂Hom_mono {n m : ℕ}
    (G G' : Fin m → MvPolynomial (Fin n) ℝ) (P : MvPolynomial (Fin m) ℝ)
    (hP : ∀ e, 0 ≤ P.coeff e)
    (hG : ∀ i a, 0 ≤ (G i).coeff a)
    (hGG' : ∀ i a, (G i).coeff a ≤ (G' i).coeff a)
    (a : Fin n →₀ ℕ) :
    (MvPolynomial.eval₂Hom MvPolynomial.C G P).coeff a ≤
      (MvPolynomial.eval₂Hom MvPolynomial.C G' P).coeff a := by
  classical
  rw [realPolynomial_coeff_eval₂Hom_eq_sum, realPolynomial_coeff_eval₂Hom_eq_sum]
  apply Finset.sum_le_sum
  intro e he
  apply mul_le_mul_of_nonneg_left _ (hP e)
  exact realPolynomial_coeff_prod_mono e.support
    (fun i => G i ^ e i) (fun i => G' i ^ e i)
    (fun i hi b => realPolynomial_coeff_pow_nonneg (G i) (hG i) (e i) b)
    (fun i hi b => realPolynomial_coeff_pow_mono (G i) (G' i) (hG i)
      (hGG' i) (e i) b) a

private lemma realFastPolynomial_coeff_mono {n : ℕ} (N : ℕ)
    (β β' : (Fin n → ℕ) → ℝ) (hβ : ∀ ν, 0 ≤ β ν)
    (hββ' : ∀ ν, β ν ≤ β' ν) (a : Fin n →₀ ℕ) :
    (realFastPolynomial N β).coeff a ≤ (realFastPolynomial N β').coeff a := by
  classical
  dsimp [realFastPolynomial]
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_le_sum
  intro ν hν
  rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs
  · exact hββ' _
  · rfl

private lemma residualCompositionLinear_mono_beta {S : AdditiveBSpec}
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ)
    (β β' δ : AdditiveFastIndex S → ℝ)
    (hF : ∀ α, 0 ≤ F α) (hβ : ∀ ν, 0 ≤ β ν)
    (hββ' : ∀ ν, β ν ≤ β' ν) (hβ' : ∀ ν, 0 ≤ β' ν)
    (hδ : ∀ ν, 0 ≤ δ ν) (μ : AdditiveFastIndex S) :
    residualCompositionLinear S F β δ μ ≤ residualCompositionLinear S F β' δ μ := by
  classical
  let n := S.left.count + S.right.count
  let N := additiveFastDegree μ
  let R := realFastPolynomial N F
  let D := realFastPolynomial N δ
  let B := realFastPolynomial N β
  let B' := realFastPolynomial N β'
  let G : Fin (n + 1) → MvPolynomial (Fin n) ℝ := fun i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else B
  let G' : Fin (n + 1) → MvPolynomial (Fin n) ℝ := fun i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else B'
  have hR : ∀ a, 0 ≤ R.coeff a := realFastPolynomial_coeff_nonneg N F hF
  have hD : ∀ a, 0 ≤ D.coeff a := realFastPolynomial_coeff_nonneg N δ hδ
  have hB : ∀ a, 0 ≤ B.coeff a := realFastPolynomial_coeff_nonneg N β hβ
  have hB' : ∀ a, 0 ≤ B'.coeff a := realFastPolynomial_coeff_nonneg N β' hβ'
  have hBB' : ∀ a, B.coeff a ≤ B'.coeff a :=
    realFastPolynomial_coeff_mono N β β' hβ hββ'
  have hG : ∀ i a, 0 ≤ (G i).coeff a := by
    intro i a
    by_cases hi : i.val < n
    · simp only [G, dif_pos hi, MvPolynomial.coeff_X]
      split_ifs <;> norm_num
    · simpa [G, hi] using hB a
  have hG' : ∀ i a, 0 ≤ (G' i).coeff a := by
    intro i a
    by_cases hi : i.val < n
    · simp only [G', dif_pos hi, MvPolynomial.coeff_X]
      split_ifs <;> norm_num
    · simpa [G', hi] using hB' a
  have hGG' : ∀ i a, (G i).coeff a ≤ (G' i).coeff a := by
    intro i a
    by_cases hi : i.val < n
    · simp only [G, G', dif_pos hi, MvPolynomial.coeff_X]
      split_ifs <;> simp
    · simpa [G, G', hi] using hBB' a
  let A := MvPolynomial.pderiv (Fin.last n) R
  have hA : ∀ a, 0 ≤ A.coeff a := by
    intro a
    dsimp [A]
    rw [MvPolynomial.coeff_pderiv]
    exact mul_nonneg (hR _) (by positivity)
  have hcompG : ∀ a, 0 ≤
      (MvPolynomial.eval₂Hom MvPolynomial.C G A).coeff a :=
    realPolynomial_coeff_eval₂_nonneg G A hG hA
  have hcompG' : ∀ a, 0 ≤
      (MvPolynomial.eval₂Hom MvPolynomial.C G' A).coeff a :=
    realPolynomial_coeff_eval₂_nonneg G' A hG' hA
  have hcompMono : ∀ a,
      (MvPolynomial.eval₂Hom MvPolynomial.C G A).coeff a ≤
        (MvPolynomial.eval₂Hom MvPolynomial.C G' A).coeff a :=
    fun a => realPolynomial_coeff_eval₂Hom_mono G G' A hA hG hGG' a
  change ((MvPolynomial.eval₂Hom MvPolynomial.C G A) * D).coeff
      (Finsupp.equivFunOnFinite.symm μ) ≤
    ((MvPolynomial.eval₂Hom MvPolynomial.C G' A) * D).coeff
      (Finsupp.equivFunOnFinite.symm μ)
  exact realPolynomial_coeff_mul_mono _ _ _ _ hcompG hcompMono hD
    (fun a => le_rfl) _

/- Proof sketch. Obtain `W₀ J₀` from `residual_low_kernel T.geometry K hK`. Fix the data and write
`G := T.geometry`, `t := T.transformCoefficient upper q R`, `t' := … R'`, `C`, `C'` the drifts,
`D μ x := t μ x - t' μ x`, `Dc` likewise, `s := residualBarrierScale S W₀ w`,
`k := residualSideDegree side`, `b := residualAnchorDifferenceBound T W₀ J₀ side`. Facts:
(i) the points `((z, w, a), u)` with `w` in the low region, `a` in the box of `R'` and `u` within
`T.stateRadius` lie in both parameter domains (`box R' ⊆ box R`, `innerRoom R ⊆ innerRoom R'`,
`polygon R ⊆ polygon R'`), so `T.majorizes` bounds `t, t', C, C'` by the majorant, and the
vertex `v := residualStartVertex G R Δ` with the same `z, a, u` lies in both domains as well
(vertex ball of `R`; polygon of `R'` if `R < R'`); (ii) `residual_anchor_agree`: both families
solve the equations of anchor `R` there; (iii) on the polygon `‖w‖ ≥ obstacle q / 2`, so
`s j⁻¹ ≤ residualBarrierLoss` and `T.majorant ≤ residualAnchorMajorant · ∏ s^ν` (`ν ≠ 0`;
`t 0 = 0` by `transform_constant_zero`, `C 0 = 0` by `drift_support`), and
`‖additiveBFieldTaylor‖ ∏ s^{-α} ≤ residualBarrierFieldMajorant` (`norm_additiveBFieldTaylor_le`
with `T.profile_room`, `T.stateRadius_small`, `T.parameterRadius_small`; pure increments by
`additiveBFieldTaylor_pure_increment`).
Strong induction on `μ ∈ B` (well-founded `<`; `B` down-closed), simultaneously for both kinds
and all `w`, `u` in the reservoir of `k μ`:
* balanced, positive left charge: `Dc μ` is the difference of the composition coefficients
  (`drift_equation` at both anchors and (ii)); `norm_additiveBCompositionCoefficient_sub_le`
  with the hypotheses at `ν < μ` (reservoir of `k ν ≤ k μ` contains that of `k μ`) and the factor
  `exp (-(depth / 8))` pulled out by linearity of `residualCompositionLinear` in `δ`;
* other balanced or imbalanced drift: both drifts vanish (`drift_support`); balanced
  transformation coefficients vanish (`transform_balanced`);
* imbalanced transformation: `e := fun w => D μ ((z, w, a), u)` satisfies on the low region
  `e' = F - (Δ (1 + Z) + κ / w) e` (`transform_equation` at both anchors and (ii)), with `Z` the
  clock-correction profile (`‖Z‖ < 1/4` by `profile_room`) and `F` the difference of the
  composition coefficients minus the difference of the drift products; bound `F` by
  `norm_additiveBCompositionCoefficient_sub_le` and `norm_additiveBDriftProduct_sub_le`, the
  state derivatives of `D ν` by Cauchy from the reservoir of `k μ - 1` (a nonzero drift factor
  `C ν'` is balanced of positive charge, so `k ν < k μ`; loss `residualReservoirCauchy`), those of
  `t'` by Cauchy from the full state disk (`4 / T.stateRadius`); the forcing is then
  `≤ M · ∏ s^μ · exp (-(depth / 8))` with `M` the bracket of `residualDifferenceBound`, and
  `∏ s^μ = residualBarrierWeight W₀ κ_μ w`. Start: `D μ v = -t' μ v` (`T.boundary` at anchor `R`),
  bounded by the majorant `≤ B0 μ · W(v)`. Continuity on the low region with the vertex from
  analyticity at both anchors. Conclude by `residual_low_kernel` with `c = 1/8`, `|κ| ≤ K |Δ|`. -/
set_option maxHeartbeats 8000000 in
/-- For two anchors `R ≤ R'`, on the low part of the polygon of `R`, the differences of the
transformation and drift coefficients at every index of a down-closed block on which the fast
power is at most `K` times the imbalance are bounded by the recursive anchor difference bound,
times the barrier weight, times `exp (-(depth / 8))`, on the state reservoir of the index's
side degree. Source: `06-additive.tex:594–664,696–726`. -/
theorem residual_anchor_difference {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ W₀ J₀ : ℝ, 1 ≤ W₀ ∧ 0 < J₀ ∧
      ∀ (side : Bool) (B : Set (AdditiveFastIndex S)),
      (∀ μ ν, ν ≤ μ → μ ∈ B → ν ∈ B) →
      (∀ μ ∈ B, additiveImbalance S μ ≠ 0 →
        |(additiveFastPower S μ : ℝ)| ≤ K * |(additiveImbalance S μ : ℝ)|) →
      ∀ (upper : Bool) (q R R' : ℝ), T.geometry.threshold < q → 4 * q < R → R ≤ R' →
      ∀ z ∈ T.geometry.innerRoom upper q R,
      ∀ a ∈ radialProfileBox S.slow (complexify S.parameterCenter) T.profileRadius
        T.parameterRadius R',
      ∀ μ ∈ B, ∀ w ∈ residualLowRegion T.geometry upper q R, ∀ u : ℂ,
        ‖u - (S.stateCenter : ℂ)‖ < residualReservoir T (residualSideDegree side μ) →
        ∀ kind : Bool,
          ‖residualCoefficientOf T kind upper q R μ ((z, w, a), u) -
              residualCoefficientOf T kind upper q R' μ ((z, w, a), u)‖ ≤
            (if kind then (residualAnchorDifferenceBound T W₀ J₀ side μ).1 else
              (residualAnchorDifferenceBound T W₀ J₀ side μ).2) *
              (∏ j, residualBarrierScale S W₀ w j ^ μ j) *
              Real.exp (-(residualVertexDepth T.geometry R w / 8)) := by
  classical
  obtain ⟨W₀, J₀, hW₀, hJ₀, hkernel⟩ := residual_low_kernel T.geometry K hK
  refine ⟨W₀, J₀, hW₀, hJ₀, ?_⟩
  intro side B hdown hratio upper q R R' hq hR hRR z hz a ha
  let b := residualAnchorDifferenceBound T W₀ J₀ side
  let β := residualAnchorMajorant T W₀
  let F := residualBarrierFieldMajorant T.geometry S W₀
  have hβ : ∀ ν, 0 ≤ β ν := residualAnchorMajorant_nonneg T W₀ hW₀
  have hF : ∀ α, 0 ≤ F α := residualBarrierFieldMajorant_nonneg T.geometry S W₀ hW₀
  have hbnn : ∀ ν, 0 ≤ (b ν).1 ∧ 0 ≤ (b ν).2 := by
    intro ν
    exact residualAnchorDifferenceBound_nonneg T W₀ J₀ side hW₀ hJ₀ ν
  have hbound : ∀ μ, μ ∈ B → ∀ w ∈ residualLowRegion T.geometry upper q R,
      ∀ u : ℂ,
        ‖u - (S.stateCenter : ℂ)‖ < residualReservoir T (residualSideDegree side μ) →
        ∀ kind : Bool,
          ‖residualCoefficientOf T kind upper q R μ ((z, w, a), u) -
              residualCoefficientOf T kind upper q R' μ ((z, w, a), u)‖ ≤
            (if kind then (b μ).1 else (b μ).2) *
              (∏ j, residualBarrierScale S W₀ w j ^ μ j) *
              Real.exp (-(residualVertexDepth T.geometry R w / 8)) := by
    intro μ
    induction μ using (wellFounded_lt (α := AdditiveFastIndex S)).induction with
    | h μ ih =>
        intro hμ w hw u hu kind
        let x : AdditiveBPoint S := ((z, w, a), u)
        let P : AdditiveFastIndex S → ℝ := fun ν =>
          ∏ j, residualBarrierScale S W₀ w j ^ ν j
        let E : ℝ := Real.exp (-(residualVertexDepth T.geometry R w / 8))
        let t : AdditiveResidualCoefficients S := T.transformCoefficient upper q R
        let t' : AdditiveResidualCoefficients S := T.transformCoefficient upper q R'
        have hbμ := hbnn μ
        have hdepth : 0 ≤ residualVertexDepth T.geometry R w :=
          residualVertexDepth_nonneg T.geometry hq hR hw
        have hEpos : 0 < E := Real.exp_pos _
        have hEle : E ≤ 1 := by
          dsimp [E]
          calc
            Real.exp (-(residualVertexDepth T.geometry R w / 8)) ≤ Real.exp 0 :=
              Real.exp_le_exp.mpr (by linarith [hdepth])
            _ = 1 := by simp
        have hPnonneg : 0 ≤ P μ := by
          dsimp [P]
          apply Finset.prod_nonneg
          intro j hj
          exact pow_nonneg (residualBarrierScale_pos S W₀ w j).le _
        have hPpos : 0 < P μ := by
          dsimp [P]
          apply Finset.prod_pos
          intro j hj
          exact pow_pos (residualBarrierScale_pos S W₀ w j) _
        have huRadius : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by
          exact lt_trans hu (lt_of_le_of_lt (residualReservoir_le_half T _)
            (half_lt_self T.stateRadius_positive))
        have huHalf : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius / 2 := by
          exact lt_of_lt_of_le hu (residualReservoir_le_half T _)
        have hcoeffs := residual_anchor_coefficients_majorized T W₀ hW₀ upper hq hR hRR
          z w a u hz hw ha huRadius
        rcases hcoeffs μ with ⟨htR, hC_R, htR', hC_R'⟩
        have hfieldR : ∀ α, ‖additiveBFieldTaylor T.geometry S upper q R x α‖ *
            (∏ j, (residualBarrierScale S W₀ w j)⁻¹ ^ α (Fin.castSucc j)) ≤ F α := by
          simpa [x, F] using residual_anchor_field_barrier_bound T W₀ hW₀ upper hq hR hRR
            z w a u hz hw ha huHalf
        have hIH : ∀ ν, ν < μ → ∀ knd : Bool,
            ‖residualCoefficientOf T knd upper q R ν x -
                residualCoefficientOf T knd upper q R' ν x‖ ≤
              (if knd then (b ν).1 else (b ν).2) * P ν * E := by
          intro ν hνμ knd
          have hνB : ν ∈ B := hdown μ ν hνμ.le hμ
          have hside := residualSideDegree_mono side hνμ.le
          have hres := residualReservoir_antitone T hside
          have huν : ‖u - (S.stateCenter : ℂ)‖ <
              residualReservoir T (residualSideDegree side ν) := lt_of_lt_of_le hu hres
          simpa [x, P, E, b] using ih ν hνμ hνB w hw u huν knd
        by_cases hbal : additiveImbalance S μ = 0
        ·
          cases kind with
          | true =>
              have htzeroR : T.transformCoefficient upper q R μ x = 0 :=
                T.transform_balanced upper q R μ x hbal
              have htzeroR' : T.transformCoefficient upper q R' μ x = 0 :=
                T.transform_balanced upper q R' μ x hbal
              have hRHS : 0 ≤ (b μ).1 * P μ * E :=
                mul_nonneg (mul_nonneg hbμ.1 hPnonneg) hEpos.le
              simpa [residualCoefficientOf, htzeroR, htzeroR', P, E, x, b] using hRHS
          | false =>
              by_cases hleft0 : additiveLeftCharge S μ = 0
              · have hczeroR : T.driftCoefficient upper q R μ x = 0 :=
                  T.drift_support upper q R μ x (Or.inl hleft0)
                have hczeroR' : T.driftCoefficient upper q R' μ x = 0 :=
                  T.drift_support upper q R' μ x (Or.inl hleft0)
                have hRHS : 0 ≤ (b μ).2 * P μ * E :=
                  mul_nonneg (mul_nonneg hbμ.2 hPnonneg) hEpos.le
                simpa [residualCoefficientOf, hczeroR, hczeroR', P, E, x, b] using hRHS
              · have hcharge : 0 < additiveLeftCharge S μ :=
                  Nat.pos_of_ne_zero (by intro hz0; exact hleft0 hz0)
                have hdomain := residual_anchor_domains T upper hq hR hRR z w a u hz hw.1 ha huRadius
                have hagree := residual_anchor_agree T.geometry S upper hq hR hRR
                  (x := x) hz.1 hw.1
                have hdriftR : T.driftCoefficient upper q R μ x =
                    additiveBCompositionCoefficient T.geometry S upper q R t μ x := by
                  have h := T.drift_equation upper q R μ x hq hR hdomain.1
                  simpa [hbal] using h
                have hdriftR' : T.driftCoefficient upper q R' μ x =
                    additiveBCompositionCoefficient T.geometry S upper q R' t' μ x := by
                  have h := T.drift_equation upper q R' μ x hq (by linarith [hR, hRR]) hdomain.2
                  simpa [hbal] using h
                have hcompAgree :
                    additiveBCompositionCoefficient T.geometry S upper q R t μ x =
                      additiveBCompositionCoefficient T.geometry S upper q R' t μ x :=
                  hagree.2.2 t μ
                have hCeq : T.driftCoefficient upper q R μ x -
                    T.driftCoefficient upper q R' μ x =
                    additiveBCompositionCoefficient T.geometry S upper q R' t μ x -
                      additiveBCompositionCoefficient T.geometry S upper q R' t' μ x := by
                  rw [hdriftR, hdriftR', hcompAgree]
                have hcoeffagree : ∀ α,
                    additiveBFieldTaylor T.geometry S upper q R x α =
                      additiveBFieldTaylor T.geometry S upper q R' x α := hagree.2.1
                have hfieldR' : ∀ α,
                    ‖additiveBFieldTaylor T.geometry S upper q R' x α‖ *
                      (∏ j, (residualBarrierScale S W₀ w j)⁻¹ ^ α (Fin.castSucc j)) ≤ F α := by
                  intro α
                  rw [← hcoeffagree α]
                  exact hfieldR α
                have hpure : ∀ α, (∀ j, α (Fin.castSucc j) = 0) → F α = 0 := by
                  intro α hα
                  have hα' : ∀ j, α (Fin.castAdd 1 j) = 0 := by
                    intro j
                    change α (Fin.castSucc j) = 0
                    exact hα j
                  simp [F, residualBarrierFieldMajorant, residualFieldMajorant, hα']
                let δbase : AdditiveFastIndex S → ℝ := fun ν =>
                  if ν < μ then (b ν).1 else 0
                let δscaled : AdditiveFastIndex S → ℝ := fun ν =>
                  if ν < μ then (b ν).1 * E else 0
                let δcap : AdditiveFastIndex S → ℝ := fun ν =>
                  if ν < μ then δscaled ν else 0
                let βlow : AdditiveFastIndex S → ℝ := fun ν =>
                  if ν < μ then β ν else 0
                have hβlow : ∀ ν, 0 ≤ βlow ν := by
                  intro ν
                  dsimp [βlow]
                  split_ifs with hν
                  · exact hβ ν
                  · exact le_rfl
                have hβlowle : ∀ ν, βlow ν ≤ β ν := by
                  intro ν
                  dsimp [βlow]
                  split_ifs with hν
                  · exact le_rfl
                  · exact hβ ν
                have hδbase : ∀ ν, 0 ≤ δbase ν := by
                  intro ν
                  dsimp [δbase]
                  split_ifs with hν
                  · exact (hbnn ν).1
                  · exact le_rfl
                have hδscaled : ∀ ν, 0 ≤ δscaled ν := by
                  intro ν
                  dsimp [δscaled]
                  split_ifs with hν
                  · exact mul_nonneg (hbnn ν).1 hEpos.le
                  · exact le_rfl
                have hδcap : ∀ ν, 0 ≤ δcap ν := by
                  intro ν
                  dsimp [δcap]
                  split_ifs with hν
                  · exact hδscaled ν
                  · exact le_rfl
                have hδcapEq : δcap = fun ν => E * δbase ν := by
                  funext ν
                  by_cases hν : ν < μ <;> simp [δcap, δscaled, δbase, hν, mul_comm]
                have ht0 : t 0 x = 0 := T.transform_constant_zero upper q R x
                have ht0' : t' 0 x = 0 := T.transform_constant_zero upper q R' x
                have htlow : ∀ ν, ν < μ → ‖t ν x‖ ≤ β ν * P ν := by
                  intro ν hν
                  have hh := (hcoeffs ν).1
                  simpa [t, x, β, P] using hh
                have ht'low : ∀ ν, ν < μ → ‖t' ν x‖ ≤ β ν * P ν := by
                  intro ν hν
                  have hh := (hcoeffs ν).2.2.1
                  simpa [t', x, β, P] using hh
                have httlow : ∀ ν, ν < μ → ‖t ν x - t' ν x‖ ≤ δscaled ν * P ν := by
                  intro ν hν
                  have hh := hIH ν hν true
                  simpa [t, t', x, P, E, b, δscaled, hν, residualCoefficientOf,
                    mul_assoc, mul_comm, mul_left_comm] using hh
                have hcompLow := norm_additiveBCompositionCoefficient_sub_le
                  T.geometry S upper q R' t t' μ x (residualBarrierScale S W₀ w)
                  (fun j => residualBarrierScale_pos S W₀ w j) F hF hpure
                  hfieldR' β δscaled hβ hδscaled ht0 ht0' htlow ht'low httlow
                have hcompLow' :
                    ‖additiveBCompositionCoefficient T.geometry S upper q R' t μ x -
                      additiveBCompositionCoefficient T.geometry S upper q R' t' μ x‖ ≤
                    P μ * residualCompositionLinear S F βlow δcap μ := by
                  simpa [βlow, δcap, δscaled] using hcompLow
                have hcompMonotone := residualCompositionLinear_mono_beta (S := S) F βlow β δcap
                  hF hβlow hβlowle hβ hδcap μ
                have hcompFull :
                    ‖additiveBCompositionCoefficient T.geometry S upper q R' t μ x -
                      additiveBCompositionCoefficient T.geometry S upper q R' t' μ x‖ ≤
                    P μ * residualCompositionLinear S F β δcap μ := by
                  exact hcompLow'.trans (mul_le_mul_of_nonneg_left hcompMonotone hPnonneg)
                have hcompScale :
                    residualCompositionLinear S F β δcap μ =
                      E * residualCompositionLinear S F β δbase μ := by
                  rw [hδcapEq]
                  exact residualCompositionLinear_scale F β δbase E μ
                have hrec2 := residualAnchorDifferenceBound_balanced_snd
                  T W₀ J₀ side μ hbal hcharge
                have htarget :
                    ‖T.driftCoefficient upper q R μ x -
                      T.driftCoefficient upper q R' μ x‖ ≤ (b μ).2 * P μ * E := by
                  calc
                    _ = ‖additiveBCompositionCoefficient T.geometry S upper q R' t μ x -
                        additiveBCompositionCoefficient T.geometry S upper q R' t' μ x‖ := by
                          rw [hCeq]
                    _ ≤ P μ * residualCompositionLinear S F β δcap μ := hcompFull
                    _ = (b μ).2 * P μ * E := by rw [hcompScale, ← hrec2]; ring
                simpa [residualCoefficientOf, P, E, b, x] using htarget
        · cases kind with
          | false =>
              have hΔ : additiveImbalance S μ ≠ 0 := fun hzero => hbal hzero
              have hczeroR : T.driftCoefficient upper q R μ x = 0 :=
                T.drift_support upper q R μ x (Or.inr hΔ)
              have hczeroR' : T.driftCoefficient upper q R' μ x = 0 :=
                T.drift_support upper q R' μ x (Or.inr hΔ)
              have hRHS : 0 ≤ (b μ).2 * P μ * E :=
                mul_nonneg (mul_nonneg hbμ.2 hPnonneg) hEpos.le
              simpa [residualCoefficientOf, hczeroR, hczeroR', P, E, x, b] using hRHS
          | true =>
              have hΔ : additiveImbalance S μ ≠ 0 := fun hzero => hbal hzero
              have hμne : μ ≠ 0 := by
                intro hzero
                subst μ
                simp [additiveImbalance, additiveLeftCharge, additiveRightCharge] at hΔ
              let Δ := additiveImbalance S μ
              let κ := (additiveFastPower S μ : ℝ)
              have hκ : |κ| ≤ K * |(Δ : ℝ)| := by
                simpa [Δ, κ] using hratio μ hμ hΔ
              let v := residualStartVertex T.geometry R Δ
              have hdomainCurrent := residual_anchor_domains T upper hq hR hRR z w a u hz hw.1 ha huRadius
              have hstartR : ((z, v, a), u) ∈ additiveBParameterDomain T.geometry S
                  T.profileRadius T.parameterRadius T.stateRadius upper q R := by
                exact ⟨hz, residualStartVertex_mem_domain T.geometry (upper := upper) hq hR Δ hΔ,
                  hdomainCurrent.1.2.2.1, huRadius⟩
              have hz' : z ∈ T.geometry.innerRoom upper q R' :=
                residual_innerRoom_anchor_subset T.geometry hRR hz
              have hvR' : v ∈ T.geometry.domain upper q R' := by
                by_cases hEq : R = R'
                · simpa [v, hEq] using
                    residualStartVertex_mem_domain T.geometry (upper := upper) hq hR Δ hΔ
                · have hlt : R < R' := lt_of_le_of_ne hRR hEq
                  exact Or.inl (Or.inl
                    (residualStartVertex_poly_of_lt T.geometry (upper := upper) hq hR hlt Δ))
              have hstartR' : ((z, v, a), u) ∈ additiveBParameterDomain T.geometry S
                  T.profileRadius T.parameterRadius T.stateRadius upper q R' :=
                ⟨hz', hvR', ha, huRadius⟩
              have hstartMajor := T.majorizes upper q R' (residualLeftPart μ)
                (residualRightPart μ) ((z, v, a), u) hq (by linarith [hR, hRR]) hstartR'
              have hidx : Fin.append (residualLeftPart μ) (residualRightPart μ) = μ :=
                residual_index_append_parts μ
              have hstartMajor' :
                  ‖T.transformCoefficient upper q R' μ ((z, v, a), u)‖ +
                    ‖T.driftCoefficient upper q R' μ ((z, v, a), u)‖ ≤
                      T.majorant (residualLeftPart μ) (residualRightPart μ) := by
                simpa only [hidx] using hstartMajor
              have hstartCoeff : ‖T.transformCoefficient upper q R' μ ((z, v, a), u)‖ ≤
                  T.majorant (residualLeftPart μ) (residualRightPart μ) := by
                exact (le_add_of_nonneg_right (norm_nonneg _)).trans hstartMajor'
              have hobsHalfV : T.geometry.obstacle / 2 < ‖v‖ :=
                residualStartVertex_obstacle_half T.geometry (upper := upper) hq hR Δ
              have hstartControl := residual_anchor_majorant_controls_of_norm T W₀ hW₀
                v hobsHalfV μ hμne
              let B0 : AdditiveFastIndex S → ℝ := fun ν =>
                T.majorant (residualLeftPart ν) (residualRightPart ν) *
                  ∏ j, residualBarrierLoss T.geometry S W₀ j ^ ν j
              have hβμ : β μ = B0 μ := by
                simp [β, B0, residualAnchorMajorant, hμne]
              let δbase : AdditiveFastIndex S → ℝ := fun ν =>
                if ν < μ then (b ν).1 else 0
              let δcbase : AdditiveFastIndex S → ℝ := fun ν =>
                if ν < μ then (b ν).2 else 0
              let βprime : AdditiveFastIndex S → ℝ := fun ν =>
                4 / T.stateRadius * β ν
              let L := residualReservoirCauchy T (residualSideDegree side μ)
              let Mcomp := residualCompositionLinear S F β δbase μ
              let Mdrift₁ := L * residualDriftMajorant S δbase β μ
              let Mdrift₂ := residualDriftMajorant S βprime δcbase μ
              let M := Mcomp + (Mdrift₁ + Mdrift₂)
              have hδbase : ∀ ν, 0 ≤ δbase ν := by
                intro ν
                dsimp [δbase]
                split_ifs with hν
                · exact (hbnn ν).1
                · exact le_rfl
              have hδcbase : ∀ ν, 0 ≤ δcbase ν := by
                intro ν
                dsimp [δcbase]
                split_ifs with hν
                · exact (hbnn ν).2
                · exact le_rfl
              have hβprime : ∀ ν, 0 ≤ βprime ν := by
                intro ν
                exact mul_nonneg (div_nonneg (by norm_num) T.stateRadius_positive.le) (hβ ν)
              have hL : 0 ≤ L := by
                dsimp [L, residualReservoirCauchy]
                exact div_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
                  T.stateRadius_positive.le
              have hMcomp : 0 ≤ Mcomp :=
                residualCompositionLinear_nonneg S F β δbase hF hβ hδbase μ
              have hMdrift₁ : 0 ≤ residualDriftMajorant S δbase β μ :=
                residualDriftMajorant_nonneg S δbase β hδbase hβ μ
              have hMdrift₂ : 0 ≤ Mdrift₂ :=
                residualDriftMajorant_nonneg S βprime δcbase hβprime hδcbase μ
              have hM : 0 ≤ M := by
                dsimp [M, Mcomp, Mdrift₁, Mdrift₂]
                exact add_nonneg hMcomp (add_nonneg (mul_nonneg hL hMdrift₁) hMdrift₂)
              have hB0 : 0 ≤ B0 μ := by
                dsimp [B0]
                apply mul_nonneg (T.majorant_nonnegative _ _)
                apply Finset.prod_nonneg
                intro j hj
                exact pow_nonneg (residualBarrierLoss_pos T.geometry S W₀ hW₀ j).le _
              have hrec1 := residualAnchorDifferenceBound_fst_imbalanced T W₀ J₀ side μ hΔ
              have hrec1' : (b μ).1 = J₀ * (B0 μ + M) := by
                have hrec1'' : (b μ).1 =
                    J₀ * (B0 μ + Mcomp + (Mdrift₁ + Mdrift₂)) := by
                  simpa [b, B0, Mcomp, Mdrift₁, Mdrift₂, L, F, β, δbase, δcbase,
                    residualAnchorDifferenceBound] using hrec1
                rw [hrec1'']
                dsimp [M]
                ring
              let e : ℂ → ℂ := fun σ =>
                T.transformCoefficient upper q R μ ((z, σ, a), u) -
                  T.transformCoefficient upper q R' μ ((z, σ, a), u)
              have hvEq : v =
                  ((if 0 < additiveImbalance S μ then -(T.geometry.factor * R)
                    else T.geometry.factor * R : ℝ) : ℂ) := by
                simp only [v, Δ, residualStartVertex, residualLeftVertex, residualRightVertex]
                by_cases hpos : 0 < additiveImbalance S μ
                · simp only [if_pos hpos]
                · simp only [if_neg hpos]
              have hvStart : e v = -T.transformCoefficient upper q R' μ ((z, v, a), u) := by
                have hboundary := T.boundary upper q R μ z a u hq hR hΔ hz
                  hdomainCurrent.1.2.2.1 huRadius
                dsimp [e]
                rw [hvEq, hboundary]
                ring
              have hstartBound : ‖e v‖ ≤ B0 μ *
                  residualBarrierWeight W₀ κ v := by
                rw [hvStart, norm_neg]
                calc
                  ‖T.transformCoefficient upper q R' μ ((z, v, a), u)‖ ≤
                      T.majorant (residualLeftPart μ) (residualRightPart μ) := hstartCoeff
                  _ ≤ β μ * (∏ j, residualBarrierScale S W₀ v j ^ μ j) := hstartControl
                  _ = B0 μ * residualBarrierWeight W₀ κ v := by
                    rw [hβμ, residualBarrierWeight_eq_product]
              let δbase : AdditiveFastIndex S → ℝ := fun ν =>
                if ν < μ then (b ν).1 else 0
              let δcbase : AdditiveFastIndex S → ℝ := fun ν =>
                if ν < μ then (b ν).2 else 0
              let βprime : AdditiveFastIndex S → ℝ := fun ν =>
                4 / T.stateRadius * β ν
              let L := residualReservoirCauchy T (residualSideDegree side μ)
              let Mcomp := residualCompositionLinear S F β δbase μ
              let Mdrift₁ := L * residualDriftMajorant S δbase β μ
              let Mdrift₂ := residualDriftMajorant S βprime δcbase μ
              let M := Mcomp + (Mdrift₁ + Mdrift₂)
              have hδbase : ∀ ν, 0 ≤ δbase ν := by
                intro ν
                dsimp [δbase]
                split_ifs with hν
                · exact (hbnn ν).1
                · exact le_rfl
              have hδcbase : ∀ ν, 0 ≤ δcbase ν := by
                intro ν
                dsimp [δcbase]
                split_ifs with hν
                · exact (hbnn ν).2
                · exact le_rfl
              have hβprime : ∀ ν, 0 ≤ βprime ν := by
                intro ν
                exact mul_nonneg (div_nonneg (by norm_num) T.stateRadius_positive.le) (hβ ν)
              have hL : 0 ≤ L := by
                dsimp [L, residualReservoirCauchy]
                exact div_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) T.stateRadius_positive.le
              have hMcomp : 0 ≤ Mcomp :=
                residualCompositionLinear_nonneg S F β δbase hF hβ hδbase μ
              have hMdrift₁ : 0 ≤ residualDriftMajorant S δbase β μ :=
                residualDriftMajorant_nonneg S δbase β hδbase hβ μ
              have hMdrift₂ : 0 ≤ Mdrift₂ :=
                residualDriftMajorant_nonneg S βprime δcbase hβprime hδcbase μ
              have hM : 0 ≤ M := by
                dsimp [M, Mcomp, Mdrift₁, Mdrift₂]
                exact add_nonneg hMcomp (add_nonneg (mul_nonneg hL hMdrift₁) hMdrift₂)
              have hB0 : 0 ≤ B0 μ := by
                dsimp [B0]
                apply mul_nonneg (T.majorant_nonnegative _ _)
                apply Finset.prod_nonneg
                intro j hj
                exact pow_nonneg (residualBarrierLoss_pos T.geometry S W₀ hW₀ j).le _
              have hrec1 := residualAnchorDifferenceBound_fst_imbalanced
                T W₀ J₀ side μ hΔ
              have hrec1' : (b μ).1 = J₀ * (B0 μ + M) := by
                have hrec1'' : (b μ).1 =
                    J₀ * (B0 μ + Mcomp + (Mdrift₁ + Mdrift₂)) := by
                  simpa [b, B0, Mcomp, Mdrift₁, Mdrift₂, L, F, β, δbase, δcbase,
                    residualAnchorDifferenceBound] using hrec1
                rw [hrec1'']
                dsimp [M]
                ring
              have hIHAt : ∀ (σ : ℂ), σ ∈ residualLowRegion T.geometry upper q R →
                  ∀ ν, ν < μ → ∀ (u' : ℂ),
                    ‖u' - (S.stateCenter : ℂ)‖ <
                      residualReservoir T (residualSideDegree side ν) →
                    ∀ knd : Bool,
                      ‖residualCoefficientOf T knd upper q R ν ((z, σ, a), u') -
                          residualCoefficientOf T knd upper q R' ν ((z, σ, a), u')‖ ≤
                        (if knd then (b ν).1 else (b ν).2) *
                          (∏ j, residualBarrierScale S W₀ σ j ^ ν j) *
                          Real.exp (-(residualVertexDepth T.geometry R σ / 8)) := by
                intro σ hσ ν hν u' hu' knd
                have hνB : ν ∈ B := hdown μ ν hν.le hμ
                exact ih ν hν hνB σ hσ u' hu' knd
              have hcompBound : ∀ (σ : ℂ),
                  σ ∈ residualLowRegion T.geometry upper q R →
                  ‖additiveBCompositionCoefficient T.geometry S upper q R' t μ
                      ((z, σ, a), u) -
                    additiveBCompositionCoefficient T.geometry S upper q R' t' μ
                      ((z, σ, a), u)‖ ≤
                    (∏ j, residualBarrierScale S W₀ σ j ^ μ j) *
                      Real.exp (-(residualVertexDepth T.geometry R σ / 8)) * Mcomp := by
                intro σ hσ
                let xσ : AdditiveBPoint S := ((z, σ, a), u)
                let Eσ : ℝ := Real.exp (-(residualVertexDepth T.geometry R σ / 8))
                let Pσ : AdditiveFastIndex S → ℝ := fun ν =>
                  ∏ j, residualBarrierScale S W₀ σ j ^ ν j
                let δσ : AdditiveFastIndex S → ℝ := fun ν =>
                  if ν < μ then (b ν).1 * Eσ else 0
                let δσCap : AdditiveFastIndex S → ℝ := fun ν =>
                  if ν < μ then δσ ν else 0
                let βσLow : AdditiveFastIndex S → ℝ := fun ν =>
                  if ν < μ then β ν else 0
                have hβσLow : ∀ ν, 0 ≤ βσLow ν := by
                  intro ν
                  dsimp [βσLow]
                  split_ifs with hν
                  · exact hβ ν
                  · exact le_rfl
                have hβσLowLe : ∀ ν, βσLow ν ≤ β ν := by
                  intro ν
                  dsimp [βσLow]
                  split_ifs with hν
                  · exact le_rfl
                  · exact hβ ν
                have hδσ : ∀ ν, 0 ≤ δσ ν := by
                  intro ν
                  dsimp [δσ]
                  split_ifs with hν
                  · exact mul_nonneg (hbnn ν).1 (Real.exp_pos _).le
                  · exact le_rfl
                have hδσCap : ∀ ν, 0 ≤ δσCap ν := by
                  intro ν
                  dsimp [δσCap]
                  split_ifs with hν
                  · exact hδσ ν
                  · exact le_rfl
                have hcoeffσ := residual_anchor_coefficients_majorized T W₀ hW₀ upper hq hR hRR
                  z σ a u hz hσ ha huRadius
                have hagreeσ := residual_anchor_agree T.geometry S upper hq hR hRR
                  (x := xσ) hz.1 hσ.1
                have hfieldσ : ∀ α,
                    ‖additiveBFieldTaylor T.geometry S upper q R' xσ α‖ *
                      (∏ j, (residualBarrierScale S W₀ σ j)⁻¹ ^ α (Fin.castSucc j)) ≤ F α := by
                  intro α
                  have hfieldRσ := residual_anchor_field_barrier_bound T W₀ hW₀ upper hq hR hRR
                    z σ a u hz hσ ha huHalf α
                  rw [← hagreeσ.2.1 α]
                  exact hfieldRσ
                have hpureσ : ∀ α, (∀ j, α (Fin.castSucc j) = 0) → F α = 0 := by
                  intro α hα
                  have hα' : ∀ j, α (Fin.castAdd 1 j) = 0 := by
                    intro j
                    change α (Fin.castSucc j) = 0
                    exact hα j
                  simp [F, residualBarrierFieldMajorant, residualFieldMajorant, hα']
                have hδσCapEq : δσCap = fun ν => Eσ *
                    (if ν < μ then (b ν).1 else 0) := by
                  funext ν
                  by_cases hν : ν < μ <;> simp [δσCap, δσ, hν, mul_comm]
                have ht0σ : t 0 xσ = 0 := T.transform_constant_zero upper q R xσ
                have ht0σ' : t' 0 xσ = 0 := T.transform_constant_zero upper q R' xσ
                have httσ : ∀ ν, ν < μ → ‖t ν xσ - t' ν xσ‖ ≤ δσ ν * Pσ ν := by
                  intro ν hν
                  have hνside := residualSideDegree_mono side hν.le
                  have hνres := residualReservoir_antitone T hνside
                  have huν : ‖u - (S.stateCenter : ℂ)‖ <
                      residualReservoir T (residualSideDegree side ν) := lt_of_lt_of_le hu hνres
                  have hh := hIHAt σ hσ ν hν u huν true
                  simpa [t, t', xσ, Eσ, Pσ, δσ, hν, residualCoefficientOf,
                    mul_assoc, mul_comm, mul_left_comm] using hh
                have hcompLowσ := norm_additiveBCompositionCoefficient_sub_le
                  T.geometry S upper q R' t t' μ xσ (residualBarrierScale S W₀ σ)
                  (fun j => residualBarrierScale_pos S W₀ σ j) F hF hpureσ
                  hfieldσ β δσ hβ hδσ ht0σ ht0σ' (fun ν hν => by
                    simpa [t, xσ, β, Pσ] using (hcoeffσ ν).1)
                  (fun ν hν => by
                    simpa [t', xσ, β, Pσ] using (hcoeffσ ν).2.2.1) httσ
                have hcompLowσ' :
                    ‖additiveBCompositionCoefficient T.geometry S upper q R' t μ xσ -
                      additiveBCompositionCoefficient T.geometry S upper q R' t' μ xσ‖ ≤
                    Pσ μ * residualCompositionLinear S F βσLow δσCap μ := by
                  simpa [βσLow, δσCap, δσ] using hcompLowσ
                have hβmonoσ : ∀ ν, βσLow ν ≤ β ν := hβσLowLe
                have hcompMonoσ := residualCompositionLinear_mono_beta (S := S) F βσLow β δσCap
                  hF hβσLow hβmonoσ hβ hδσCap μ
                have hcompFullσ :
                    ‖additiveBCompositionCoefficient T.geometry S upper q R' t μ xσ -
                      additiveBCompositionCoefficient T.geometry S upper q R' t' μ xσ‖ ≤
                    Pσ μ * residualCompositionLinear S F β δσCap μ :=
                  hcompLowσ'.trans (mul_le_mul_of_nonneg_left hcompMonoσ
                    (Finset.prod_nonneg fun j hj => pow_nonneg
                      (residualBarrierScale_pos S W₀ σ j).le _))
                have hcompScaleσ : residualCompositionLinear S F β δσCap μ =
                    Eσ * residualCompositionLinear S F β (fun ν =>
                      if ν < μ then (b ν).1 else 0) μ := by
                  rw [hδσCapEq]
                  exact residualCompositionLinear_scale F β
                    (fun ν => if ν < μ then (b ν).1 else 0) Eσ μ
                have hcompBoundσ :
                    ‖additiveBCompositionCoefficient T.geometry S upper q R' t μ xσ -
                      additiveBCompositionCoefficient T.geometry S upper q R' t' μ xσ‖ ≤
                    Pσ μ * Eσ * Mcomp := by
                  calc
                    _ ≤ Pσ μ * residualCompositionLinear S F β δσCap μ := hcompFullσ
                    _ = Pσ μ * (Eσ * residualCompositionLinear S F β
                        (fun ν => if ν < μ then (b ν).1 else 0) μ) := by rw [hcompScaleσ]
                    _ = Pσ μ * Eσ * Mcomp := by simp [Mcomp, δbase]; ring
                simpa [xσ, Eσ, Pσ] using hcompBoundσ
              have hDriftProductBound : ∀ (σ : ℂ),
                  σ ∈ residualLowRegion T.geometry upper q R →
                  ‖additiveBDriftProduct S t (T.driftCoefficient upper q R) μ ((z, σ, a), u) -
                    additiveBDriftProduct S t' (T.driftCoefficient upper q R') μ ((z, σ, a), u)‖ ≤
                  (∏ j, residualBarrierScale S W₀ σ j ^ μ j) *
                    Real.exp (-(residualVertexDepth T.geometry R σ / 8)) *
                    (Mdrift₁ + Mdrift₂) := by
                intro σ hσ
                let xσ : AdditiveBPoint S := ((z, σ, a), u)
                let Eσ : ℝ := Real.exp (-(residualVertexDepth T.geometry R σ / 8))
                let Pσ : AdditiveFastIndex S → ℝ := fun ν =>
                  ∏ j, residualBarrierScale S W₀ σ j ^ ν j
                let δσ : AdditiveFastIndex S → ℝ := fun ν =>
                  if ν < μ then (b ν).1 * Eσ else 0
                let δcσ : AdditiveFastIndex S → ℝ := fun ν =>
                  if ν < μ then (b ν).2 * Eσ else 0
                let cR : AdditiveResidualCoefficients S := T.driftCoefficient upper q R
                let cR' : AdditiveResidualCoefficients S := T.driftCoefficient upper q R'
                have hδσNonneg : ∀ ν, 0 ≤ δσ ν := by
                  intro ν
                  dsimp [δσ]
                  split_ifs with hν
                  · exact mul_nonneg (hbnn ν).1 (Real.exp_pos _).le
                  · exact le_rfl
                have hδcσNonneg : ∀ ν, 0 ≤ δcσ ν := by
                  intro ν
                  dsimp [δcσ]
                  split_ifs with hν
                  · exact mul_nonneg (hbnn ν).2 (Real.exp_pos _).le
                  · exact le_rfl
                have hPσNonneg : ∀ ν, 0 ≤ Pσ ν := by
                  intro ν
                  dsimp [Pσ]
                  apply Finset.prod_nonneg
                  intro j hj
                  exact pow_nonneg (residualBarrierScale_pos S W₀ σ j).le _
                have hcoeffσ := residual_anchor_coefficients_majorized T W₀ hW₀ upper hq hR hRR
                  z σ a u hz hσ ha huRadius
                have hdomainσ := residual_anchor_domains T upper hq hR hRR z σ a u
                  hz hσ.1 ha huRadius
                have hβprime : ∀ ν, 0 ≤ βprime ν := by
                  intro ν
                  exact mul_nonneg (div_nonneg (by norm_num) T.stateRadius_positive.le) (hβ ν)
                have hL' : 0 ≤ L := hL
                have hd : ∀ ν, DifferentiableAt ℂ (fun v => t ν ((z, σ, a), v)) u ∧
                    DifferentiableAt ℂ (fun v => t' ν ((z, σ, a), v)) u := by
                  intro ν
                  refine ⟨?_, ?_⟩
                  · exact (residual_transform_state_slice_analyticAt T upper q R ν z σ a u
                      hq hR hdomainσ.1).differentiableAt
                  · exact (residual_transform_state_slice_analyticAt T upper q R' ν z σ a u
                      hq (by linarith [hR, hRR]) hdomainσ.2).differentiableAt
                have hPmul (ν ν' : AdditiveFastIndex S) (hpair : ν + ν' = μ) :
                    Pσ ν * Pσ ν' = Pσ μ := by
                  have h := (residualBarrierProduct_add W₀ σ ν ν').symm
                  rw [hpair] at h
                  simpa [Pσ] using h
                have h₁ : ∀ ν ν', ν + ν' = μ →
                    ‖deriv (fun v => t ν ((z, σ, a), v) - t' ν ((z, σ, a), v)) u‖ *
                      ‖cR ν' xσ‖ ≤ L * (δσ ν * β ν') * Pσ μ := by
                  intro ν ν' hpair
                  by_cases hc0 : cR ν' xσ = 0
                  · have hrhs : 0 ≤ L * (δσ ν * β ν') * Pσ μ :=
                      mul_nonneg (mul_nonneg hL' (mul_nonneg (hδσNonneg ν) (hβ ν')))
                        (hPσNonneg μ)
                    simpa [cR, xσ, hc0] using hrhs
                  · have hkν'pos : 0 < residualSideDegree side ν' :=
                      residualSideDegree_pos_of_drift T side upper q R ν' xσ hc0
                    have hsideAdd : residualSideDegree side μ =
                        residualSideDegree side ν + residualSideDegree side ν' := by
                      rw [← hpair]
                      exact residualSideDegree_add side ν ν'
                    have hkμpos : 0 < residualSideDegree side μ := by
                      rw [hsideAdd]
                      omega
                    have hkνle : residualSideDegree side ν ≤
                        residualSideDegree side μ - 1 := by
                      rw [hsideAdd]
                      omega
                    have hν'ne : ν' ≠ 0 := by
                      intro hz0
                      subst ν'
                      have : residualSideDegree side (0 : AdditiveFastIndex S) = 0 := by
                        simp [residualSideDegree, residualLeftPart, residualRightPart]
                      omega
                    have hνle : ν ≤ μ := by
                      intro i
                      have hi : ν i + ν' i = μ i := by
                        simpa using congrFun hpair i
                      exact (Nat.le_add_right (ν i) (ν' i)).trans hi.le
                    have hνne : ν ≠ μ := by
                      intro heq
                      apply hν'ne
                      ext i
                      have hi : ν i + ν' i = μ i := by
                        simpa using congrFun hpair i
                      have he : ν i = μ i := congrFun heq i
                      have hs : ν i + ν' i = ν i + 0 := by simpa [he] using hi
                      exact Nat.add_left_cancel hs
                    have hνlt : ν < μ := lt_iff_le_and_ne.mpr ⟨hνle, hνne⟩
                    let rBig := residualReservoir T (residualSideDegree side μ - 1)
                    let gap := rBig - residualReservoir T (residualSideDegree side μ)
                    have hgap := residualReservoir_step_gap T hkμpos
                    have hgapPos : 0 < gap := by
                      dsimp [gap, rBig]
                      rw [hgap]
                      exact div_pos T.stateRadius_positive (by positivity)
                    have hgapInv : gap⁻¹ = L := by
                      dsimp [gap, rBig, L]
                      rw [hgap]
                      dsimp [residualReservoirCauchy]
                      field_simp [ne_of_gt T.stateRadius_positive]
                      <;> ring
                    have hprevLe : rBig ≤ residualReservoir T (residualSideDegree side ν) :=
                      residualReservoir_antitone T hkνle
                    have hroomGap : dist u (S.stateCenter : ℂ) + gap < rBig := by
                      rw [dist_eq_norm]
                      dsimp [gap, rBig]
                      linarith [hu, hgap]
                    let gD : ℂ → ℂ := fun v =>
                      t ν ((z, σ, a), v) - t' ν ((z, σ, a), v)
                    have hdiffOn : DifferentiableOn ℂ gD
                        (Metric.ball (S.stateCenter : ℂ) rBig) := by
                      intro v hv
                      have hvnorm : ‖v - (S.stateCenter : ℂ)‖ < rBig := by
                        simpa [Metric.mem_ball, dist_eq_norm] using hv
                      have hsmall : rBig ≤ T.stateRadius / 2 := by
                        dsimp [rBig]
                        exact residualReservoir_le_half T _
                      have hvState : ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius :=
                        lt_trans hvnorm (lt_of_le_of_lt hsmall
                          (half_lt_self T.stateRadius_positive))
                      have hdomv := residual_anchor_domains T upper hq hR hRR z σ a v
                        hz hσ.1 ha hvState
                      have hanalR := residual_transform_state_slice_analyticAt T upper q R ν
                        z σ a v hq hR hdomv.1
                      have hanalR' := residual_transform_state_slice_analyticAt T upper q R' ν
                        z σ a v hq (by linarith [hR, hRR]) hdomv.2
                      have hdiff : DifferentiableAt ℂ
                          (fun v => t ν ((z, σ, a), v) - t' ν ((z, σ, a), v)) v :=
                        hanalR.differentiableAt.sub hanalR'.differentiableAt
                      simpa [gD] using hdiff.differentiableWithinAt
                    have hboundOn : ∀ v ∈ Metric.ball (S.stateCenter : ℂ) rBig,
                        ‖gD v‖ ≤ (b ν).1 * Pσ ν * Eσ := by
                      intro v hv
                      have hvnorm : ‖v - (S.stateCenter : ℂ)‖ < rBig := by
                        simpa [Metric.mem_ball, dist_eq_norm] using hv
                      have hsmall : rBig ≤ T.stateRadius / 2 := by
                        dsimp [rBig]
                        exact residualReservoir_le_half T _
                      have huν : ‖v - (S.stateCenter : ℂ)‖ <
                          residualReservoir T (residualSideDegree side ν) :=
                        lt_of_lt_of_le hvnorm hprevLe
                      have hh := hIHAt σ hσ ν hνlt v huν true
                      simpa [gD, Pσ, Eσ, residualCoefficientOf] using hh
                    have hderivCauchy := norm_deriv_le_of_ball_gap hgapPos hroomGap
                      hdiffOn hboundOn
                    have hδval : δσ ν = (b ν).1 * Eσ := by simp [δσ, hνlt]
                    have hderivBound : ‖deriv gD u‖ ≤ L * (δσ ν * Pσ ν) := by
                      calc
                        ‖deriv gD u‖ ≤ ((b ν).1 * Pσ ν * Eσ) / gap := by
                          simpa [gD] using hderivCauchy
                        _ = L * (δσ ν * Pσ ν) := by
                          rw [div_eq_mul_inv, hgapInv, hδval]
                          ring
                    have hCbound : ‖cR ν' xσ‖ ≤ β ν' * Pσ ν' := by
                      simpa [cR, xσ, β, Pσ] using (hcoeffσ ν').2.1
                    calc
                      ‖deriv gD u‖ * ‖cR ν' xσ‖ ≤
                          (L * (δσ ν * Pσ ν)) * ‖cR ν' xσ‖ :=
                            mul_le_mul_of_nonneg_right hderivBound (norm_nonneg _)
                      _ ≤ (L * (δσ ν * Pσ ν)) * (β ν' * Pσ ν') :=
                            mul_le_mul_of_nonneg_left hCbound
                              (mul_nonneg hL' (mul_nonneg (hδσNonneg ν) (hPσNonneg ν)))
                      _ = L * (δσ ν * β ν') * (Pσ ν * Pσ ν') := by ring
                      _ = L * (δσ ν * β ν') * Pσ μ := by rw [hPmul ν ν' hpair]
                have h₂ : ∀ ν ν', ν + ν' = μ →
                    ‖deriv (fun v => t' ν ((z, σ, a), v)) u‖ *
                      ‖cR ν' xσ - cR' ν' xσ‖ ≤ (βprime ν * δcσ ν') * Pσ μ := by
                  intro ν ν' hpair
                  by_cases hν0 : ν = 0
                  · have hzeroFun :
                        (fun v => t' 0 ((z, σ, a), v)) = fun _ => 0 := by
                      funext v
                      exact T.transform_constant_zero upper q R' ((z, σ, a), v)
                    have hzeroDeriv : deriv (fun v => t' 0 ((z, σ, a), v)) u = 0 := by
                      rw [hzeroFun, deriv_const]
                    have hrhs : 0 ≤ (βprime ν * δcσ ν') * Pσ μ :=
                      mul_nonneg (mul_nonneg (hβprime ν) (hδcσNonneg ν')) (hPσNonneg μ)
                    simpa [hν0, hzeroDeriv] using hrhs
                  · have hν'le : ν' ≤ μ := by
                      intro i
                      have hi : ν i + ν' i = μ i := by
                        simpa using congrFun hpair i
                      calc
                        ν' i ≤ ν' i + ν i := Nat.le_add_right _ _
                        _ = ν i + ν' i := Nat.add_comm _ _
                        _ = μ i := hi
                    have hν'ne : ν' ≠ μ := by
                      intro heq
                      apply hν0
                      ext i
                      have hi : ν i + ν' i = μ i := by
                        simpa using congrFun hpair i
                      have he : ν' i = μ i := congrFun heq i
                      have hs : ν i + ν' i = 0 + ν' i := by simpa [he] using hi
                      exact Nat.add_right_cancel hs
                    have hν'lt : ν' < μ := lt_iff_le_and_ne.mpr ⟨hν'le, hν'ne⟩
                    have hν'side := residualSideDegree_mono side hν'le
                    have huν' : ‖u - (S.stateCenter : ℂ)‖ <
                        residualReservoir T (residualSideDegree side ν') :=
                      lt_of_lt_of_le hu (residualReservoir_antitone T hν'side)
                    have hprev := hIHAt σ hσ ν' hν'lt u huν' false
                    have hdiffC : ‖cR ν' xσ - cR' ν' xσ‖ ≤ δcσ ν' * Pσ ν' := by
                      calc
                        _ ≤ ((b ν').2 * Pσ ν') * Eσ := by
                          simpa [cR, cR', xσ, Pσ, Eσ, residualCoefficientOf] using hprev
                        _ = δcσ ν' * Pσ ν' := by
                          simp [δcσ, hν'lt, Eσ]
                          ring
                    have hcontrolν : ν = 0 ∨
                        T.majorant (residualLeftPart ν) (residualRightPart ν) ≤
                          β ν * Pσ ν := by
                      exact Or.inr (residual_anchor_majorant_controls T W₀ hW₀
                        upper hq hσ ν hν0)
                    have hderivT' := residual_transform_state_derivative_bound T W₀ hW₀
                      upper hq hR hRR z σ a u hz hσ ha huHalf ν hcontrolν
                    have hderivBound : ‖deriv (fun v => t' ν ((z, σ, a), v)) u‖ ≤
                        βprime ν * Pσ ν := by
                      simpa [t', βprime, Pσ, xσ] using hderivT'
                    calc
                      ‖deriv (fun v => t' ν ((z, σ, a), v)) u‖ *
                          ‖cR ν' xσ - cR' ν' xσ‖ ≤
                          (βprime ν * Pσ ν) * ‖cR ν' xσ - cR' ν' xσ‖ :=
                            mul_le_mul_of_nonneg_right hderivBound (norm_nonneg _)
                      _ ≤ (βprime ν * Pσ ν) * (δcσ ν' * Pσ ν') :=
                            mul_le_mul_of_nonneg_left hdiffC
                              (mul_nonneg (hβprime ν) (hPσNonneg ν))
                      _ = (βprime ν * δcσ ν') * (Pσ ν * Pσ ν') := by ring
                      _ = (βprime ν * δcσ ν') * Pσ μ := by rw [hPmul ν ν' hpair]
                have hSnonneg : ∀ j, 0 ≤ residualBarrierScale S W₀ σ j := by
                  intro j
                  exact (residualBarrierScale_pos S W₀ σ j).le
                have hdriftDiff := norm_additiveBDriftProduct_sub_le S t cR t' cR' μ xσ
                  (residualBarrierScale S W₀ σ) hSnonneg δσ β βprime δcσ
                  hδσNonneg hβ hβprime hδcσNonneg L hL' hd h₁ h₂
                have hδσEq : δσ = fun ν => Eσ * δbase ν := by
                  funext ν
                  by_cases hν : ν < μ <;> simp [δσ, δbase, hν, mul_comm]
                have hδcσEq : δcσ = fun ν => Eσ * δcbase ν := by
                  funext ν
                  by_cases hν : ν < μ <;> simp [δcσ, δcbase, hν, mul_comm]
                have hscaleDrift₁ : residualDriftMajorant S δσ β μ =
                    Eσ * residualDriftMajorant S δbase β μ := by
                  rw [hδσEq]
                  exact residualDriftMajorant_scale_left (S := S) δbase β Eσ μ
                have hscaleDrift₂ : residualDriftMajorant S βprime δcσ μ =
                    Eσ * residualDriftMajorant S βprime δcbase μ := by
                  rw [hδcσEq]
                  exact residualDriftMajorant_scale_right (S := S) βprime δcbase Eσ μ
                have hDriftProductBoundσ :
                    ‖additiveBDriftProduct S t cR μ xσ - additiveBDriftProduct S t' cR' μ xσ‖ ≤
                      Pσ μ * Eσ * (Mdrift₁ + Mdrift₂) := by
                  calc
                    _ ≤ Pσ μ *
                        (L * residualDriftMajorant S δσ β μ +
                          residualDriftMajorant S βprime δcσ μ) := hdriftDiff
                    _ = Pσ μ * Eσ * (Mdrift₁ + Mdrift₂) := by
                          rw [hscaleDrift₁, hscaleDrift₂]
                          dsimp [Mdrift₁, Mdrift₂, L]
                          ring
                simpa [xσ, Eσ, Pσ] using hDriftProductBoundσ
              let Y : Set ℂ := insert v (residualLowRegion T.geometry upper q R)
              let γ : ℂ := a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) * z
              let Z : ℂ → ℂ := fun σ => γ / σ
              let A : ℂ → ℂ := fun σ => (Δ : ℂ) * (1 + Z σ) + (κ : ℂ) / σ
              let F : ℂ → ℂ := fun σ => deriv e σ + A σ * e σ
              have hdomY : ∀ σ, σ ∈ Y →
                  ((z, σ, a), u) ∈ additiveBParameterDomain T.geometry S
                    T.profileRadius T.parameterRadius T.stateRadius upper q R := by
                intro σ hσ
                rcases Set.mem_insert_iff.mp hσ with hvertex | hlow
                · subst σ
                  exact hstartR
                · exact (residual_anchor_domains T upper hq hR hRR z σ a u
                    hz hlow.1 ha huRadius).1
              have hdomY' : ∀ σ, σ ∈ Y →
                  ((z, σ, a), u) ∈ additiveBParameterDomain T.geometry S
                    T.profileRadius T.parameterRadius T.stateRadius upper q R' := by
                intro σ hσ
                rcases Set.mem_insert_iff.mp hσ with hvertex | hlow
                · subst σ
                  exact hstartR'
                · exact (residual_anchor_domains T upper hq hR hRR z σ a u
                    hz hlow.1 ha huRadius).2
              have hprofileY : ∀ σ, σ ∈ Y →
                  ‖lateralSlowProfiles T.geometry S.slow upper q R (z, σ, a)‖ <
                    min S.profileRadius (1 / 4) := by
                intro σ hσ
                exact T.profile_room upper q R ((z, σ, a), u) hq hR (hdomY σ hσ)
              have hZeq : ∀ σ, σ ∈ Y → Z σ =
                  lateralSlowProfiles T.geometry S.slow upper q R (z, σ, a)
                    (Fin.last S.slow.count) := by
                intro σ hσ
                have hσdomain : σ ∈ T.geometry.domain upper q R :=
                  (hdomY σ hσ).2.1
                have hlast := residual_lateralSlowProfiles_last_eq T.geometry S.slow
                  (p := S.ordinaryDimension) upper q R hq hR (z, σ, a) hz hσdomain
                simpa [Z, γ] using hlast.symm
              have hσnorm : ∀ σ, σ ∈ Y → 0 < ‖σ‖ := by
                intro σ hσ
                rcases Set.mem_insert_iff.mp hσ with hvertex | hlow
                · subst σ
                  have hhalf : 0 < T.geometry.obstacle / 2 :=
                    div_pos T.geometry.obstacle_positive (by norm_num)
                  exact hhalf.trans hobsHalfV
                · have hqpos : 0 < q := by linarith [T.geometry.threshold_large, hq]
                  have hbase : 0 < T.geometry.obstacle * q / 2 :=
                    div_pos (mul_pos T.geometry.obstacle_positive hqpos) (by norm_num)
                  exact hbase.trans (residualLow_norm_lower_bound T.geometry hq hlow)
              have hnonzero : ∀ σ, σ ∈ Y → σ ≠ 0 := by
                intro σ hσ hzero
                have hn := hσnorm σ hσ
                rw [hzero, norm_zero] at hn
                exact (lt_irrefl 0) hn
              have hZcont : ContinuousOn Z Y := by
                dsimp [Z]
                exact continuousOn_const.div continuousOn_id (fun σ hσ => hnonzero σ hσ)
              have hZbound : ∀ σ, σ ∈ Y → ‖Z σ‖ ≤ 1 / 4 := by
                intro σ hσ
                rw [hZeq σ hσ]
                have hcoord := norm_le_pi_norm
                  (lateralSlowProfiles T.geometry S.slow upper q R (z, σ, a))
                  (Fin.last S.slow.count)
                exact ((hcoord.trans_lt (hprofileY σ hσ)).le).trans
                  (min_le_right _ _)
              have heAnalytic : ∀ σ, σ ∈ Y → AnalyticAt ℂ e σ := by
                intro σ hσ
                have hRslice := residual_transform_lateral_slice_analyticAt T upper q R μ
                  hq hR z σ a u (hdomY σ hσ)
                have hR'slice := residual_transform_lateral_slice_analyticAt T upper q R' μ
                  hq (lt_of_lt_of_le hR hRR) z σ a u (hdomY' σ hσ)
                change AnalyticAt ℂ
                  (fun ξ => T.transformCoefficient upper q R μ ((z, ξ, a), u) -
                    T.transformCoefficient upper q R' μ ((z, ξ, a), u)) σ
                exact hRslice.sub hR'slice
              have hecont : ContinuousOn e Y := by
                intro σ hσ
                exact (heAnalytic σ hσ).continuousAt.continuousWithinAt
              have hderivCont : ContinuousOn (fun σ => deriv e σ) Y := by
                intro σ hσ
                exact ((heAnalytic σ hσ).deriv.continuousAt).continuousWithinAt
              have hAcont : ContinuousOn A Y := by
                dsimp [A]
                exact (continuousOn_const.mul (continuousOn_const.add hZcont)).add
                  (continuousOn_const.div continuousOn_id
                    (fun σ hσ => hnonzero σ hσ))
              have hFcont : ContinuousOn F Y := by
                dsimp [F]
                exact hderivCont.add (hAcont.mul hecont)
              have hPweight : P μ = residualBarrierWeight W₀ κ w := by
                simpa [P, κ] using residualBarrierWeight_eq_product S W₀ w μ
              have hEquarter : E = Real.exp
                  (-((1 / 8 : ℝ) * residualVertexDepth T.geometry R w)) := by
                dsimp [E]
                congr 1
                ring
              have hFform : ∀ σ, σ ∈ residualLowRegion T.geometry upper q R →
                  F σ =
                    (additiveBCompositionCoefficient T.geometry S upper q R' t μ
                        ((z, σ, a), u) -
                      additiveBCompositionCoefficient T.geometry S upper q R' t' μ
                        ((z, σ, a), u)) -
                    (additiveBDriftProduct S t (T.driftCoefficient upper q R) μ
                        ((z, σ, a), u) -
                      additiveBDriftProduct S t' (T.driftCoefficient upper q R') μ
                        ((z, σ, a), u)) := by
                intro σ hσ
                let xσ : AdditiveBPoint S := ((z, σ, a), u)
                have hdomains := residual_anchor_domains T upper hq hR hRR z σ a u
                  hz hσ.1 ha huRadius
                have hagreeσ := residual_anchor_agree T.geometry S upper hq hR hRR
                  (x := xσ) hz.1 hσ.1
                have hprofileEq := congrFun hagreeσ.1 (Fin.last S.slow.count)
                have hA₁ : (additiveImbalance S μ : ℂ) *
                    (1 + lateralSlowProfiles T.geometry S.slow upper q R
                      (z, σ, a) (Fin.last S.slow.count)) +
                    (additiveFastPower S μ : ℂ) / σ = A σ := by
                  change (Δ : ℂ) *
                    (1 + lateralSlowProfiles T.geometry S.slow upper q R
                      (z, σ, a) (Fin.last S.slow.count)) + (κ : ℂ) / σ = A σ
                  dsimp [A]
                  rw [← hZeq σ (Or.inr hσ)]
                have hA₂ : (additiveImbalance S μ : ℂ) *
                    (1 + lateralSlowProfiles T.geometry S.slow upper q R'
                      (z, σ, a) (Fin.last S.slow.count)) +
                    (additiveFastPower S μ : ℂ) / σ = A σ := by
                  rw [← hprofileEq]
                  exact hA₁
                have heqR := T.transform_equation upper q R μ xσ hq hR hΔ hdomains.1
                have heqR' := T.transform_equation upper q R' μ xσ hq
                  (lt_of_lt_of_le hR hRR) hΔ hdomains.2
                rw [hA₁] at heqR
                rw [hA₂] at heqR'
                have hraw := (heqR.sub heqR').deriv
                have hfun :
                    (fun ξ : ℂ => T.transformCoefficient upper q R μ ((z, ξ, a), u)) -
                        (fun ξ => T.transformCoefficient upper q R' μ ((z, ξ, a), u)) =
                      (fun ξ => T.transformCoefficient upper q R μ ((z, ξ, a), u) -
                        T.transformCoefficient upper q R' μ ((z, ξ, a), u)) := by
                  funext ξ
                  rfl
                rw [hfun] at hraw
                have hraw' : deriv e σ =
                    (additiveBCompositionCoefficient T.geometry S upper q R t μ xσ -
                      additiveBDriftProduct S t (T.driftCoefficient upper q R) μ xσ -
                      A σ * t μ xσ) -
                    (additiveBCompositionCoefficient T.geometry S upper q R' t' μ xσ -
                      additiveBDriftProduct S t' (T.driftCoefficient upper q R') μ xσ -
                      A σ * t' μ xσ) := by
                  simpa [e, xσ, t, t'] using hraw
                have hcompSame := hagreeσ.2.2 t μ
                change deriv e σ + A σ * e σ = _
                rw [hraw']
                dsimp [e]
                rw [hcompSame]
                ring
              have hODE : ∀ σ, σ ∈ residualLowRegion T.geometry upper q R →
                  HasDerivAt e (F σ - A σ * e σ) σ := by
                intro σ hσ
                have hderivVal : deriv e σ = F σ - A σ * e σ := by
                  dsimp [F]
                  ring
                simpa [hderivVal] using
                  (heAnalytic σ (Or.inr hσ)).differentiableAt.hasDerivAt
              have hFbound : ∀ σ, σ ∈ residualLowRegion T.geometry upper q R →
                  ‖F σ‖ ≤ M * residualBarrierWeight W₀ κ σ *
                    Real.exp (-((1 / 8 : ℝ) * residualVertexDepth T.geometry R σ)) := by
                intro σ hσ
                let Eσ : ℝ := Real.exp (-(residualVertexDepth T.geometry R σ / 8))
                let Pσ : ℝ := ∏ j, residualBarrierScale S W₀ σ j ^ μ j
                have hPσweight : Pσ = residualBarrierWeight W₀ κ σ := by
                  simpa [Pσ, κ] using residualBarrierWeight_eq_product S W₀ σ μ
                have hEσquarter : Eσ = Real.exp
                    (-((1 / 8 : ℝ) * residualVertexDepth T.geometry R σ)) := by
                  dsimp [Eσ]
                  congr 1
                  ring
                have hcomp := hcompBound σ hσ
                have hdrift := hDriftProductBound σ hσ
                rw [hFform σ hσ]
                calc
                  ‖additiveBCompositionCoefficient T.geometry S upper q R' t μ
                        ((z, σ, a), u) -
                      additiveBCompositionCoefficient T.geometry S upper q R' t' μ
                        ((z, σ, a), u) -
                      (additiveBDriftProduct S t (T.driftCoefficient upper q R) μ
                        ((z, σ, a), u) -
                       additiveBDriftProduct S t' (T.driftCoefficient upper q R') μ
                        ((z, σ, a), u))‖ ≤
                    ‖additiveBCompositionCoefficient T.geometry S upper q R' t μ
                        ((z, σ, a), u) -
                      additiveBCompositionCoefficient T.geometry S upper q R' t' μ
                        ((z, σ, a), u)‖ +
                      ‖additiveBDriftProduct S t (T.driftCoefficient upper q R) μ
                        ((z, σ, a), u) -
                       additiveBDriftProduct S t' (T.driftCoefficient upper q R') μ
                        ((z, σ, a), u)‖ := norm_sub_le _ _
                  _ ≤ Pσ * Eσ * Mcomp + Pσ * Eσ * (Mdrift₁ + Mdrift₂) :=
                    add_le_add hcomp hdrift
                  _ = M * Pσ * Eσ := by dsimp [M]; ring
                  _ = M * residualBarrierWeight W₀ κ σ *
                      Real.exp (-((1 / 8 : ℝ) * residualVertexDepth T.geometry R σ)) := by
                    rw [hPσweight, hEσquarter]
              have hkernelResult := hkernel upper q R hq hR Δ hΔ κ hκ
                Z e F (B0 μ) M (1 / 8 : ℝ) (by norm_num) (by norm_num)
                (by simpa [Y] using hZcont) (by simpa [Y] using hZbound)
                (by simpa [Y] using hFcont) hFbound (by simpa [Y] using hecont)
                (by simpa [A] using hODE) hstartBound w hw
              have hresult : ‖e w‖ ≤ (b μ).1 * P μ * E := by
                calc
                  ‖e w‖ ≤ J₀ * (B0 μ + M) *
                      residualBarrierWeight W₀ κ w *
                      Real.exp (-((1 / 8 : ℝ) * residualVertexDepth T.geometry R w)) :=
                    hkernelResult
                  _ = (b μ).1 * P μ * E := by
                    rw [← hrec1', ← hPweight, ← hEquarter]
              simpa [residualCoefficientOf, e, P, E] using hresult
  intro μ hμ w hw u hu kind
  exact hbound μ hμ w hw u hu kind

end Hilbert16.AdditiveB
