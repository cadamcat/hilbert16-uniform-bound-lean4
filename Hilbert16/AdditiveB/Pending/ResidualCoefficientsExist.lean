import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveB.Pending.CompositionAnalytic
import Hilbert16.AdditiveB.Pending.CompositionCongr
import Hilbert16.AdditiveB.Pending.DriftProductAnalytic
import Hilbert16.AdditiveB.Pending.DriftProductCongr
import Hilbert16.AdditiveB.Pending.ResidualDomainOpen
import Hilbert16.AdditiveB.Pending.ResidualFieldTaylor
import Hilbert16.AdditiveB.Pending.ResidualPureIncrement
import Hilbert16.AdditiveB.Pending.ResidualSolve
import Hilbert16.AdditiveB.Pending.ResidualStage
import Hilbert16.AdditiveB.ResidualParts
import Hilbert16.AdditiveB.ResidualRecursion
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBDriftProduct
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldTaylor
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveResidualCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # The actual residual coefficient system exists -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.AdditiveA

/- Proof sketch. Take `transformCoefficient := residualTransform S G ρ η r`,
`driftCoefficient := residualDrift S G ρ η r` (`ResidualRecursion.lean`). Write `U` for the
domain (open: `isOpen_additiveBParameterDomain`), `t, c` for the two families at fixed
`upper q R` with `G.threshold < q`, `4 q < R`, and `P N := residualStage … N`.
(a) Supports, for all `x` (no domain): by `residualStage_spec` at `N = |μ| + 1`, the definition
of `residualStep` gives `t μ = 0` if `additiveImbalance S μ = 0` and `c μ = 0` unless
`additiveLeftCharge S μ ≠ 0 ∧ additiveImbalance S μ = 0`. In particular `t 0 = 0`, `c 0 = 0`.
(b) Strong induction on `N`: all `t μ`, `c μ` with `|μ| < N` are analytic on `U`. Step for
`|μ| = N`: by `residualStage_spec`, `(P N).1 ν`, `(P N).2 ν` are `t ν`, `c ν` (for `|ν| < N`) or
`0`, so analytic; `analyticOnNhd_additiveBFieldTaylor`, `…CompositionCoefficient`,
`…DriftProduct` make `residualForcing … (P N).1 (P N).2 μ` and the composition analytic.
For imbalanced `μ`, `exists_residualSolves` gives a solution, so `residualSolve` is
`Classical.choose` of it and satisfies `ResidualSolves` (`Classical.choose_spec`); this gives
analyticity, the derivative identity with forcing `residualForcing … (P N).1 (P N).2 μ x`, and
the boundary value.
(c) Equations: on `U`, `additiveBFieldTaylor_pure_increment` gives `hpure`;
`additiveBCompositionCoefficient_congr` and `additiveBDriftProduct_congr` (with (a)) replace
`(P N).1, (P N).2` by `t, c` at index `μ`, giving `drift_equation` and `transform_equation`;
`boundary` is the third part of `ResidualSolves`. -/
private lemma residualTransform_balanced (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ) (upper : Bool) (q R : ℝ)
    (μ : AdditiveFastIndex S) (h : additiveImbalance S μ = 0) :
    residualTransform S G profileRadius parameterRadius stateRadius upper q R μ = 0 := by
  dsimp [residualTransform, residualStage, residualStep]
  simp [h]

private lemma residualDrift_support (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ) (upper : Bool) (q R : ℝ)
    (μ : AdditiveFastIndex S)
    (h : additiveLeftCharge S μ = 0 ∨ additiveImbalance S μ ≠ 0) :
    residualDrift S G profileRadius parameterRadius stateRadius upper q R μ = 0 := by
  dsimp [residualDrift, residualStage, residualStep]
  have hcond : ¬ (additiveLeftCharge S μ ≠ 0 ∧ additiveImbalance S μ = 0) := by
    intro ⟨h1, h2⟩
    cases h with
    | inl hl => exact h1 hl
    | inr hi => exact hi h2
  simp [hcond]

private lemma residualStage_zero_fst (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ) (upper : Bool) (q R : ℝ) (N : ℕ) :
    (residualStage S G profileRadius parameterRadius stateRadius upper q R N).1 0 = 0 := by
  have h := (residualStage_spec S G profileRadius parameterRadius stateRadius upper q R N 0).1
  rw [h]
  have h_imb : additiveImbalance S 0 = 0 := by
    simp [additiveImbalance, additiveLeftCharge, additiveRightCharge]
  rw [residualTransform_balanced S G profileRadius parameterRadius stateRadius upper q R 0 h_imb]
  split_ifs <;> rfl

private lemma residualStage_zero_snd (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ) (upper : Bool) (q R : ℝ) (N : ℕ) :
    (residualStage S G profileRadius parameterRadius stateRadius upper q R N).2 0 = 0 := by
  have h := (residualStage_spec S G profileRadius parameterRadius stateRadius upper q R N 0).2
  rw [h]
  have h_left : additiveLeftCharge S 0 = 0 := by
    simp [additiveLeftCharge]
  rw [residualDrift_support S G profileRadius parameterRadius stateRadius upper q R 0 (Or.inl h_left)]
  split_ifs <;> rfl

private lemma finiteFastPolynomial_zero_of_zero {n : ℕ} (c : (Fin n → ℕ) → ℂ) (hc : c 0 = 0) :
    finiteFastPolynomial 0 c = 0 := by
  dsimp [finiteFastPolynomial]
  apply Finset.sum_eq_zero
  intro ν hν
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν
  have h_all_zero : (fun i => (ν i).val) = 0 := by
    funext i
    have : (ν i).val ≤ ∑ j, (ν j).val :=
      Finset.single_le_sum (f := fun j => (ν j).val) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have : (ν i).val = 0 := by omega
    exact this
  have hc0 : c (fun i => (ν i).val) = 0 := by
    rw [h_all_zero, hc]
  rw [hc0]
  exact map_zero (MvPolynomial.monomial _)

private lemma composition_zero_at_zero (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) (q R : ℝ) (t : AdditiveResidualCoefficients S)
    (x : AdditiveBPoint S)
    (hpure : ∀ α : Fin (S.left.count + S.right.count + 1) → ℕ,
      (∀ i, α (Fin.castAdd 1 i) = 0) → additiveBFieldTaylor G S upper q R x α = 0)
    (h0 : t 0 x = 0) :
    additiveBCompositionCoefficient G S upper q R t 0 x = 0 := by
  have h_deg0 : additiveFastDegree (0 : AdditiveFastIndex S) = 0 := by
    simp [additiveFastDegree]
  have hcongr := additiveBCompositionCoefficient_congr G S upper q R t 0 0 x hpure h0 rfl
    (fun ν h => by rw [h_deg0] at h; exact (Nat.not_lt_zero _ h).elim)
  rw [hcongr]
  dsimp [additiveBCompositionCoefficient]
  rw [h_deg0]
  have hF : finiteFastPolynomial 0 (additiveBFieldTaylor G S upper q R x) = 0 := by
    apply finiteFastPolynomial_zero_of_zero
    exact hpure 0 (fun _ => rfl)
  rw [hF, MvPolynomial.eval₂_zero]
  simp

private lemma fastIndex_zero_of_balanced_charge (S : AdditiveBSpec) (μ : AdditiveFastIndex S)
    (h_bal : additiveImbalance S μ = 0) (h_left : additiveLeftCharge S μ = 0) :
    μ = 0 := by
  have h_right : additiveRightCharge S μ = 0 := by
    dsimp [additiveImbalance] at h_bal
    omega
  dsimp [additiveLeftCharge] at h_left
  have h_left_zero : ∀ i : Fin S.left.count, μ (Fin.castAdd S.right.count i) = 0 := by
    intro i
    have h_le : S.left.weight i * μ (Fin.castAdd S.right.count i) ≤
        ∑ j : Fin S.left.count, S.left.weight j * μ (Fin.castAdd S.right.count j) :=
      Finset.single_le_sum (f := fun j => S.left.weight j * μ (Fin.castAdd S.right.count j))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [h_left] at h_le
    have h_pos : 0 < S.left.weight i := S.left.positive i
    have h_zero : S.left.weight i * μ (Fin.castAdd S.right.count i) = 0 := Nat.le_zero.mp h_le
    cases Nat.mul_eq_zero.mp h_zero with
    | inl hl => exact (ne_of_gt h_pos hl).elim
    | inr hr => exact hr
  dsimp [additiveRightCharge] at h_right
  have h_right_zero : ∀ i : Fin S.right.count, μ (Fin.natAdd S.left.count i) = 0 := by
    intro i
    have h_le : S.right.weight i * μ (Fin.natAdd S.left.count i) ≤
        ∑ j : Fin S.right.count, S.right.weight j * μ (Fin.natAdd S.left.count j) :=
      Finset.single_le_sum (f := fun j => S.right.weight j * μ (Fin.natAdd S.left.count j))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [h_right] at h_le
    have h_pos : 0 < S.right.weight i := S.right.positive i
    have h_zero : S.right.weight i * μ (Fin.natAdd S.left.count i) = 0 := Nat.le_zero.mp h_le
    cases Nat.mul_eq_zero.mp h_zero with
    | inl hl => exact (ne_of_gt h_pos hl).elim
    | inr hr => exact hr
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact h_left_zero i
  · exact h_right_zero i

private lemma residual_coefficients_analytic_at_stage
    (S : AdditiveBSpec) (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (profileRadius parameterRadius stateRadius : ℝ)
    (hroom : ResidualProfileRoom S G profileRadius parameterRadius stateRadius)
    (hη : parameterRadius ≤ S.parameterRadius) (hr : stateRadius ≤ S.stateRadius)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) (N : ℕ) :
    (∀ μ, additiveFastDegree μ < N →
      AnalyticOnNhd ℂ (residualTransform S G profileRadius parameterRadius stateRadius upper q R μ)
        (additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R)) ∧
    (∀ μ, additiveFastDegree μ < N →
      AnalyticOnNhd ℂ (residualDrift S G profileRadius parameterRadius stateRadius upper q R μ)
        (additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R)) := by
  let U := additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R
  have hU : IsOpen U := isOpen_additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R
  have hF_an : ∀ α, AnalyticOnNhd ℂ (fun x => additiveBFieldTaylor G S upper q R x α) U :=
    fun α => analyticOnNhd_additiveBFieldTaylor S G profileRadius parameterRadius stateRadius upper q R hq hR hroom hη hr α
  induction N with
  | zero =>
    refine ⟨fun μ h => (Nat.not_lt_zero _ h).elim, fun μ h => (Nat.not_lt_zero _ h).elim⟩
  | succ N ih =>
    obtain ⟨ih_t, ih_c⟩ := ih
    let P_N := residualStage S G profileRadius parameterRadius stateRadius upper q R N
    have hP1 (ν : AdditiveFastIndex S) : AnalyticOnNhd ℂ (P_N.1 ν) U := by
      have hspec := (residualStage_spec S G profileRadius parameterRadius stateRadius upper q R N ν).1
      rw [hspec]
      split_ifs with h_lt
      · exact ih_t ν h_lt
      · exact analyticOnNhd_const
    have hP2 (ν : AdditiveFastIndex S) : AnalyticOnNhd ℂ (P_N.2 ν) U := by
      have hspec := (residualStage_spec S G profileRadius parameterRadius stateRadius upper q R N ν).2
      rw [hspec]
      split_ifs with h_lt
      · exact ih_c ν h_lt
      · exact analyticOnNhd_const
    refine ⟨fun μ h_deg => ?_, fun μ h_deg => ?_⟩
    · have h_cases : additiveFastDegree μ < N ∨ additiveFastDegree μ = N := by omega
      rcases h_cases with h_lt | h_eq
      · exact ih_t μ h_lt
      · have ht_step : residualTransform S G profileRadius parameterRadius stateRadius upper q R μ =
            if additiveImbalance S μ = 0 then 0 else
              residualSolve S G profileRadius parameterRadius stateRadius upper q R μ
                (residualForcing G S upper q R P_N.1 P_N.2 μ) := by
          dsimp [residualTransform, residualStage, residualStep]
          simp [h_eq]
          rfl
        rw [ht_step]
        split_ifs with h_imb
        · exact analyticOnNhd_const
        · have hcomp := analyticOnNhd_additiveBCompositionCoefficient G S upper q R P_N.1 μ hF_an hP1
          have hdrift := analyticOnNhd_additiveBDriftProduct S hU P_N.1 P_N.2 μ hP1 hP2
          have hforc : AnalyticOnNhd ℂ (residualForcing G S upper q R P_N.1 P_N.2 μ) U :=
            hcomp.sub hdrift
          have hsolves : ∃ s, ResidualSolves S G profileRadius parameterRadius stateRadius upper q R μ
              (residualForcing G S upper q R P_N.1 P_N.2 μ) s :=
            exists_residualSolves S G hG profileRadius parameterRadius stateRadius upper q R hq hR μ h_imb
              (residualForcing G S upper q R P_N.1 P_N.2 μ) hforc
          have hsolve_def : residualSolve S G profileRadius parameterRadius stateRadius upper q R μ
              (residualForcing G S upper q R P_N.1 P_N.2 μ) = Classical.choose hsolves := dif_pos hsolves
          rw [hsolve_def]
          exact (Classical.choose_spec hsolves).1
    · have h_cases : additiveFastDegree μ < N ∨ additiveFastDegree μ = N := by omega
      rcases h_cases with h_lt | h_eq
      · exact ih_c μ h_lt
      · have hc_step : residualDrift S G profileRadius parameterRadius stateRadius upper q R μ =
            if additiveLeftCharge S μ ≠ 0 ∧ additiveImbalance S μ = 0 then
              additiveBCompositionCoefficient G S upper q R P_N.1 μ else 0 := by
          dsimp [residualDrift, residualStage, residualStep]
          simp [h_eq]
          rfl
        rw [hc_step]
        split_ifs with h_cond
        · exact analyticOnNhd_additiveBCompositionCoefficient G S upper q R P_N.1 μ hF_an hP1
        · exact analyticOnNhd_const

private lemma residualSolves_spec (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (hG : StandardGeometry G) (profileRadius parameterRadius stateRadius : ℝ)
    (hroom : ResidualProfileRoom S G profileRadius parameterRadius stateRadius)
    (hη : parameterRadius ≤ S.parameterRadius) (hr : stateRadius ≤ S.stateRadius)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R)
    (μ : AdditiveFastIndex S) (h_imb : additiveImbalance S μ ≠ 0) :
    ResidualSolves S G profileRadius parameterRadius stateRadius upper q R μ
      (residualForcing G S upper q R
        (residualStage S G profileRadius parameterRadius stateRadius upper q R (additiveFastDegree μ)).1
        (residualStage S G profileRadius parameterRadius stateRadius upper q R (additiveFastDegree μ)).2 μ)
      (residualTransform S G profileRadius parameterRadius stateRadius upper q R μ) := by
  let U := additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R
  have hU : IsOpen U := isOpen_additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R
  have hF_an : ∀ α, AnalyticOnNhd ℂ (fun x => additiveBFieldTaylor G S upper q R x α) U :=
    fun α => analyticOnNhd_additiveBFieldTaylor S G profileRadius parameterRadius stateRadius upper q R hq hR hroom hη hr α
  let N := additiveFastDegree μ
  let P_N := residualStage S G profileRadius parameterRadius stateRadius upper q R N
  have han := residual_coefficients_analytic_at_stage S G hG profileRadius parameterRadius stateRadius hroom hη hr upper q R hq hR N
  have hP1 (ν : AdditiveFastIndex S) : AnalyticOnNhd ℂ (P_N.1 ν) U := by
    have hspec := (residualStage_spec S G profileRadius parameterRadius stateRadius upper q R N ν).1
    rw [hspec]
    split_ifs with h_lt
    · exact han.1 ν h_lt
    · exact analyticOnNhd_const
  have hP2 (ν : AdditiveFastIndex S) : AnalyticOnNhd ℂ (P_N.2 ν) U := by
    have hspec := (residualStage_spec S G profileRadius parameterRadius stateRadius upper q R N ν).2
    rw [hspec]
    split_ifs with h_lt
    · exact han.2 ν h_lt
    · exact analyticOnNhd_const
  have hcomp := analyticOnNhd_additiveBCompositionCoefficient G S upper q R P_N.1 μ hF_an hP1
  have hdrift := analyticOnNhd_additiveBDriftProduct S hU P_N.1 P_N.2 μ hP1 hP2
  have hforc : AnalyticOnNhd ℂ (residualForcing G S upper q R P_N.1 P_N.2 μ) U :=
    hcomp.sub hdrift
  have hsolves := exists_residualSolves S G hG profileRadius parameterRadius stateRadius upper q R hq hR μ h_imb
    (residualForcing G S upper q R P_N.1 P_N.2 μ) hforc
  have ht_step : residualTransform S G profileRadius parameterRadius stateRadius upper q R μ =
      residualSolve S G profileRadius parameterRadius stateRadius upper q R μ
        (residualForcing G S upper q R P_N.1 P_N.2 μ) := by
    dsimp [residualTransform, residualStage, residualStep]
    simp [h_imb]
    rfl
  have hsolve_def : residualSolve S G profileRadius parameterRadius stateRadius upper q R μ
      (residualForcing G S upper q R P_N.1 P_N.2 μ) = Classical.choose hsolves := dif_pos hsolves
  rw [ht_step, hsolve_def]
  exact Classical.choose_spec hsolves

/-- The actual coefficient system of the residual transformation exists on every residual
domain whose profiles stay in the profile box. Source: `06-additive.tex:247–281`. -/
theorem exists_residual_coefficients (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (hG : StandardGeometry G) (profileRadius parameterRadius stateRadius : ℝ)
    (hroom : ResidualProfileRoom S G profileRadius parameterRadius stateRadius)
    (hη : parameterRadius ≤ S.parameterRadius) (hr : stateRadius ≤ S.stateRadius) :
    Nonempty (ResidualCoefficients S G profileRadius parameterRadius stateRadius) := by
  refine ⟨{
    transformCoefficient := residualTransform S G profileRadius parameterRadius stateRadius
    driftCoefficient := residualDrift S G profileRadius parameterRadius stateRadius
    transform_analytic := fun upper q R μ hq hR =>
      (residual_coefficients_analytic_at_stage S G hG profileRadius parameterRadius stateRadius
        hroom hη hr upper q R hq hR (additiveFastDegree μ + 1)).1 μ (Nat.lt_succ_self _)
    drift_analytic := fun upper q R μ hq hR =>
      (residual_coefficients_analytic_at_stage S G hG profileRadius parameterRadius stateRadius
        hroom hη hr upper q R hq hR (additiveFastDegree μ + 1)).2 μ (Nat.lt_succ_self _)
    transform_balanced := fun upper q R μ x h_bal => by
      have := residualTransform_balanced S G profileRadius parameterRadius stateRadius upper q R μ h_bal
      rw [this]; rfl
    drift_support := fun upper q R μ x h_supp => by
      have := residualDrift_support S G profileRadius parameterRadius stateRadius upper q R μ h_supp
      rw [this]; rfl
    drift_equation := fun upper q R μ x hq hR hx => by
      by_cases h_imb : additiveImbalance S μ = 0
      · rw [if_pos h_imb]
        by_cases h_left : additiveLeftCharge S μ = 0
        · have h_mu0 : μ = 0 := fastIndex_zero_of_balanced_charge S μ h_imb h_left
          subst h_mu0
          have h_left0 : additiveLeftCharge S 0 = 0 := by simp [additiveLeftCharge]
          have hc0 := residualDrift_support S G profileRadius parameterRadius stateRadius upper q R 0 (Or.inl h_left0)
          rw [hc0]
          dsimp
          have h_imb0 : additiveImbalance S 0 = 0 := by simp [additiveImbalance, additiveLeftCharge, additiveRightCharge]
          have ht0 := residualTransform_balanced S G profileRadius parameterRadius stateRadius upper q R 0 h_imb0
          have ht0_x : residualTransform S G profileRadius parameterRadius stateRadius upper q R 0 x = 0 := by rw [ht0]; rfl
          have hpure_x : ∀ α : Fin (S.left.count + S.right.count + 1) → ℕ, (∀ i, α (Fin.castAdd 1 i) = 0) →
              additiveBFieldTaylor G S upper q R x α = 0 :=
            fun α hα => additiveBFieldTaylor_pure_increment S G profileRadius parameterRadius stateRadius upper q R hq hR hroom hη hr x hx α hα
          exact (composition_zero_at_zero G S upper q R _ x hpure_x ht0_x).symm
        · have hc_step : residualDrift S G profileRadius parameterRadius stateRadius upper q R μ =
              additiveBCompositionCoefficient G S upper q R
                (residualStage S G profileRadius parameterRadius stateRadius upper q R (additiveFastDegree μ)).1 μ := by
            dsimp [residualDrift, residualStage, residualStep]
            simp [h_left, h_imb]
          rw [hc_step]
          let N := additiveFastDegree μ
          let P_N := residualStage S G profileRadius parameterRadius stateRadius upper q R N
          let t := residualTransform S G profileRadius parameterRadius stateRadius upper q R
          apply additiveBCompositionCoefficient_congr G S upper q R P_N.1 t μ x
          · intro α hα
            exact additiveBFieldTaylor_pure_increment S G profileRadius parameterRadius stateRadius upper q R hq hR hroom hη hr x hx α hα
          · have := residualStage_zero_fst S G profileRadius parameterRadius stateRadius upper q R N
            rw [this]; rfl
          · have h_imb0 : additiveImbalance S 0 = 0 := by simp [additiveImbalance, additiveLeftCharge, additiveRightCharge]
            have ht0 : t 0 = 0 := residualTransform_balanced S G profileRadius parameterRadius stateRadius upper q R 0 h_imb0
            rw [ht0]; rfl
          · intro ν hν
            have := (residualStage_spec S G profileRadius parameterRadius stateRadius upper q R N ν).1
            rw [this]
            split_ifs with h_lt
            · rfl
            · exact False.elim (h_lt hν)
      · rw [if_neg h_imb]
        have := residualDrift_support S G profileRadius parameterRadius stateRadius upper q R μ (Or.inr h_imb)
        rw [this]; rfl
    transform_equation := fun upper q R μ x hq hR h_imb hx => by
      have h_spec := residualSolves_spec S G hG profileRadius parameterRadius stateRadius
        hroom hη hr upper q R hq hR μ h_imb
      have hderiv := h_spec.2.1 x hx
      let N := additiveFastDegree μ
      let P_N := residualStage S G profileRadius parameterRadius stateRadius upper q R N
      let t := residualTransform S G profileRadius parameterRadius stateRadius upper q R
      let c := residualDrift S G profileRadius parameterRadius stateRadius upper q R
      have hcomp_eq : additiveBCompositionCoefficient G S upper q R P_N.1 μ x =
          additiveBCompositionCoefficient G S upper q R t μ x := by
        apply additiveBCompositionCoefficient_congr G S upper q R P_N.1 t μ x
        · intro α hα
          exact additiveBFieldTaylor_pure_increment S G profileRadius parameterRadius stateRadius upper q R hq hR hroom hη hr x hx α hα
        · have := residualStage_zero_fst S G profileRadius parameterRadius stateRadius upper q R N
          rw [this]; rfl
        · have h_imb0 : additiveImbalance S 0 = 0 := by simp [additiveImbalance, additiveLeftCharge, additiveRightCharge]
          have ht0 : t 0 = 0 := residualTransform_balanced S G profileRadius parameterRadius stateRadius upper q R 0 h_imb0
          rw [ht0]; rfl
        · intro ν hν
          have := (residualStage_spec S G profileRadius parameterRadius stateRadius upper q R N ν).1
          rw [this]
          split_ifs with h_lt
          · rfl
          · exact False.elim (h_lt hν)
      have hdrift_eq : additiveBDriftProduct S P_N.1 P_N.2 μ x =
          additiveBDriftProduct S t c μ x := by
        apply additiveBDriftProduct_congr S P_N.1 t P_N.2 c μ x
        · exact residualStage_zero_fst S G profileRadius parameterRadius stateRadius upper q R N
        · have h_imb0 : additiveImbalance S 0 = 0 := by simp [additiveImbalance, additiveLeftCharge, additiveRightCharge]
          exact residualTransform_balanced S G profileRadius parameterRadius stateRadius upper q R 0 h_imb0
        · have := residualStage_zero_snd S G profileRadius parameterRadius stateRadius upper q R N
          rw [this]; rfl
        · have h_left0 : additiveLeftCharge S 0 = 0 := by simp [additiveLeftCharge]
          have hc0 : c 0 = 0 := residualDrift_support S G profileRadius parameterRadius stateRadius upper q R 0 (Or.inl h_left0)
          rw [hc0]; rfl
        · intro ν hν
          have := (residualStage_spec S G profileRadius parameterRadius stateRadius upper q R N ν).1
          rw [this]
          split_ifs with h_lt
          · rfl
          · exact False.elim (h_lt hν)
        · intro ν hν
          have := (residualStage_spec S G profileRadius parameterRadius stateRadius upper q R N ν).2
          rw [this]
          split_ifs with h_lt
          · rfl
          · exact False.elim (h_lt hν)
      have hforc_eq : residualForcing G S upper q R P_N.1 P_N.2 μ x =
          additiveBCompositionCoefficient G S upper q R t μ x - additiveBDriftProduct S t c μ x := by
        dsimp [residualForcing]
        rw [hcomp_eq, hdrift_eq]
      rw [hforc_eq] at hderiv
      exact hderiv
    boundary := fun upper q R μ z a u hq hR h_imb hz ha hu => by
      have h_spec := residualSolves_spec S G hG profileRadius parameterRadius stateRadius
        hroom hη hr upper q R hq hR μ h_imb
      exact h_spec.2.2 z a u hz ha hu
  }⟩

end Hilbert16.AdditiveB
