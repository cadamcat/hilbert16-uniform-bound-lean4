import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.AdditiveB.Pending.FormalCompositionAnalytic
import Hilbert16.AdditiveB.Pending.FormalCompositionCongr
import Hilbert16.AdditiveB.Pending.FormalConvolutionCongr
import Hilbert16.AdditiveB.Pending.FormalDerivAnalytic
import Hilbert16.AdditiveB.Pending.FormalDriftAnalytic
import Hilbert16.AdditiveB.Pending.FormalEquations
import Hilbert16.AdditiveB.Pending.FormalSupport
import Hilbert16.AdditiveB.Pending.FormalTaylorAnalytic
import Hilbert16.AdditiveB.Pending.FormalTaylorPure
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowState
import Hilbert16.Blueprint.PrimitiveModels
/-! # The formal residual coefficients are analytic on the field box -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma formalSlowPolynomial_congr {j : ℕ} {f g : ℕ → ℂ}
    (h : ∀ i, i ≤ j → f i = g i) :
    formalSlowPolynomial f j = formalSlowPolynomial g j := by
  unfold formalSlowPolynomial
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (by simp only [Finset.mem_range] at hi; omega)]

private lemma formalSlowPolynomial_eq_zero {j : ℕ} {f : ℕ → ℂ}
    (h : ∀ i, i ≤ j → f i = 0) :
    formalSlowPolynomial f j = 0 := by
  unfold formalSlowPolynomial
  apply Finset.sum_eq_zero
  intro i hi
  simp [h i (by simp only [Finset.mem_range] at hi; omega)]

private lemma residualFormalFieldBox_isOpen (S : AdditiveBSpec) :
    IsOpen (residualFormalFieldBox S) := by
  unfold residualFormalFieldBox additiveBFormalBox
  have hprof : Continuous (fun x : AdditiveBSlowArguments S =>
      fun i : Fin (S.slow.count + 1) =>
        x (Fin.castAdd (1 + S.ordinaryDimension) i)) := by
    fun_prop
  have hord : Continuous (fun x : AdditiveBSlowArguments S =>
      (fun i : Fin (1 + S.ordinaryDimension) =>
        x (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S) := by
    fun_prop
  exact (isOpen_lt (continuous_norm.comp hprof) continuous_const).inter
    (isOpen_lt (continuous_norm.comp hord) continuous_const)

/-- Every formal residual coefficient is analytic on the field box.
Source: `06-additive.tex:285–316,475–493`. -/
theorem analyticOnNhd_residualFormalCoeffs (S : AdditiveBSpec) (kind : Bool)
    (μ : AdditiveFastIndex S) (j : ℕ) :
    AnalyticOnNhd ℂ (residualFormalCoeffs S kind μ j) (residualFormalFieldBox S) := by
  classical
  let U := residualFormalFieldBox S
  let r₁ := min S.profileRadius (1 / 2)
  let r₂ := min S.parameterRadius S.stateRadius
  have hUopen : IsOpen U := by simpa [U] using residualFormalFieldBox_isOpen S
  have hP : ∀ j N, ∀ μ : AdditiveFastIndex S, additiveFastDegree μ = N →
      ∀ k, AnalyticOnNhd ℂ (residualFormalCoeffs S k μ j) U := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ihj =>
      intro N
      induction N using Nat.strong_induction_on with
      | h N ihN =>
        intro μ hμ k
        let c₀ : AdditiveBFormalArray S := fun k ν i x =>
          if i < j ∨ (i = j ∧ additiveFastDegree ν < N) then
            residualFormalCoeffs S k ν i x else 0
        have hc₀_eq_low (k : Bool) (ν : AdditiveFastIndex S)
            (hν : additiveFastDegree ν < N) (i : ℕ) (hi : i ≤ j) :
            c₀ k ν i = residualFormalCoeffs S k ν i := by
          have hkeep : i < j ∨ (i = j ∧ additiveFastDegree ν < N) := by
            rcases lt_or_eq_of_le hi with hlt | heq
            · exact Or.inl hlt
            · exact Or.inr ⟨heq, hν⟩
          funext x
          simp [c₀, hkeep]
        have hc₀_eq_lt (k : Bool) (ν : AdditiveFastIndex S) (i : ℕ)
            (hi : i < j) : c₀ k ν i = residualFormalCoeffs S k ν i := by
          funext x
          simp [c₀, hi]
        have hdegree_lt_N (ν : AdditiveFastIndex S)
            (hν : additiveFastDegree ν < additiveFastDegree μ) :
            additiveFastDegree ν < N := by
          rw [← hμ]
          exact hν
        have hcoeff : ∀ k (ν : AdditiveFastIndex S) i,
            AnalyticOnNhd ℂ (c₀ k ν i) U := by
          intro k ν i
          by_cases hkeep : i < j ∨ (i = j ∧ additiveFastDegree ν < N)
          · rcases hkeep with hi | ⟨hij, hν⟩
            · rw [hc₀_eq_lt k ν i hi]
              exact ihj i hi (additiveFastDegree ν) ν rfl k
            · rw [hc₀_eq_low k ν hν i (le_of_eq hij)]
              simpa [hij] using ihN (additiveFastDegree ν) hν ν rfl k
          · simpa [c₀, hkeep] using
              (analyticOnNhd_const (𝕜 := ℂ) (s := U) (v := (0 : ℂ)))
        have hzeroT : ∀ i, residualFormalCoeffs S true (0 : AdditiveFastIndex S) i = 0 := by
          intro i
          funext x
          apply (residualFormalCoeffs_support S).1
          simp [additiveImbalance, additiveLeftCharge, additiveRightCharge]
        have hzeroD : ∀ i, residualFormalCoeffs S false (0 : AdditiveFastIndex S) i = 0 := by
          intro i
          funext x
          apply (residualFormalCoeffs_support S).2
          left
          simp [additiveLeftCharge]
        have hc₀zeroT : ∀ i, c₀ true (0 : AdditiveFastIndex S) i = 0 := by
          intro i
          by_cases hkeep : i < j ∨
              (i = j ∧ additiveFastDegree (0 : AdditiveFastIndex S) < N)
          · simpa [c₀, hkeep] using hzeroT i
          · funext x
            simp [c₀, hkeep]
        have hc₀zeroD : ∀ i, c₀ false (0 : AdditiveFastIndex S) i = 0 := by
          intro i
          by_cases hkeep : i < j ∨
              (i = j ∧ additiveFastDegree (0 : AdditiveFastIndex S) < N)
          · simpa [c₀, hkeep] using hzeroD i
          · funext x
            simp [c₀, hkeep]
        have hderivZeroT (i : ℕ) :
            formalStateDeriv S (residualFormalCoeffs S true (0 : AdditiveFastIndex S) i) = 0 := by
          funext x
          simp [formalStateDeriv, hzeroT]
        have hc₀derivZeroT (i : ℕ) :
            formalStateDeriv S (c₀ true (0 : AdditiveFastIndex S) i) = 0 := by
          funext x
          simp [formalStateDeriv, hc₀zeroT]
        have htaylor : ∀ α,
            AnalyticOnNhd ℂ (fun x => residualFormalTaylor S x α) U := by
          intro α
          simpa [U] using analyticOnNhd_residualFormalTaylor S α
        have hcoeffT : ∀ ν i, AnalyticOnNhd ℂ (c₀ true ν i) U := by
          intro ν i
          exact hcoeff true ν i
        have hcoeffD : ∀ ν i, AnalyticOnNhd ℂ (c₀ false ν i) U := by
          intro ν i
          exact hcoeff false ν i
        have hstate : ∀ ν i,
            AnalyticOnNhd ℂ (formalStateDeriv S (c₀ true ν i)) U ∧
              AnalyticOnNhd ℂ (formalEuler S (c₀ true ν i)) U := by
          intro ν i
          exact analyticOnNhd_formalStateDeriv_formalEuler S r₁ r₂ (c₀ true ν i)
            (by simpa [U, r₁, r₂, residualFormalFieldBox] using hcoeffT ν i)
        have hcompAnalytic :=
          analyticOnNhd_residualFormalComposition S c₀ μ j htaylor hcoeffT
        have hderivAnalytic : ∀ ν i,
            AnalyticOnNhd ℂ (formalStateDeriv S (c₀ true ν i)) U :=
          fun ν i => (hstate ν i).1
        have hdriftAnalytic :=
          analyticOnNhd_residualFormalDrift S c₀ μ j hderivAnalytic hcoeffD
        have hprofileAnalytic :
            AnalyticOnNhd ℂ
              (fun x : AdditiveBSlowArguments S =>
                formalProfiles S x (Fin.last S.slow.count)) U := by
          change AnalyticOnNhd ℂ
            (fun x : AdditiveBSlowArguments S =>
              x (Fin.castAdd (1 + S.ordinaryDimension) (Fin.last S.slow.count))) U
          exact (ContinuousLinearMap.proj (R := ℂ)
            (Fin.castAdd (1 + S.ordinaryDimension) (Fin.last S.slow.count)) :
              AdditiveBSlowArguments S →L[ℂ] ℂ).analyticOnNhd U
        have hdenAnalytic : AnalyticOnNhd ℂ
            (fun x : AdditiveBSlowArguments S =>
              (additiveImbalance S μ : ℂ) *
                (1 + formalProfiles S x (Fin.last S.slow.count))) U := by
          exact analyticOnNhd_const.mul (analyticOnNhd_const.add hprofileAnalytic)
        have hprofileBound {x : AdditiveBSlowArguments S} (hx : x ∈ U) :
            ‖formalProfiles S x (Fin.last S.slow.count)‖ < 1 / 2 := by
          unfold U residualFormalFieldBox additiveBFormalBox at hx
          exact (norm_le_pi_norm (formalProfiles S x) (Fin.last S.slow.count)).trans_lt
            (lt_of_lt_of_le hx.1 (min_le_right _ _))
        have hdenNe (himb : additiveImbalance S μ ≠ 0)
            (x : AdditiveBSlowArguments S) (hx : x ∈ U) :
            ((additiveImbalance S μ : ℂ) *
              (1 + formalProfiles S x (Fin.last S.slow.count))) ≠ 0 := by
          apply mul_ne_zero
          · exact_mod_cast himb
          · intro hzero
            have hz : formalProfiles S x (Fin.last S.slow.count) = -1 := by
              linear_combination hzero
            have hbound := hprofileBound hx
            rw [hz] at hbound
            norm_num at hbound
        have hnum : AnalyticOnNhd ℂ
            (fun x => residualFormalComposition S c₀ μ j x - residualFormalDrift S c₀ μ j x -
              (if j = 0 then 0 else formalEuler S (c₀ true μ (j - 1)) x -
                (((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ)) *
                  c₀ true μ (j - 1) x)) U := by
          have htransport : AnalyticOnNhd ℂ
              (fun x => if j = 0 then 0 else formalEuler S (c₀ true μ (j - 1)) x -
                (((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ)) *
                  c₀ true μ (j - 1) x) U := by
            by_cases hj : j = 0
            · simpa [hj] using
                (analyticOnNhd_const (𝕜 := ℂ) (s := U) (v := (0 : ℂ)))
            · simp only [hj, ite_false]
              exact (hstate μ (j - 1)).2.sub
                (analyticOnNhd_const.mul (hcoeffT μ (j - 1)))
          exact (hcompAnalytic.sub hdriftAnalytic).sub htransport
        have hnextAnalytic : AnalyticOnNhd ℂ (residualFormalNext S c₀ k μ j) U := by
          cases k with
          | false =>
            change AnalyticOnNhd ℂ
              (fun x => if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ
                then residualFormalComposition S c₀ μ j x else 0) U
            by_cases hcond : additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ
            · simpa [hcond] using hcompAnalytic
            · simpa [hcond] using
                (analyticOnNhd_const (𝕜 := ℂ) (s := U) (v := (0 : ℂ)))
          | true =>
            change AnalyticOnNhd ℂ
              (fun x => if additiveImbalance S μ = 0 then 0 else
                (residualFormalComposition S c₀ μ j x - residualFormalDrift S c₀ μ j x -
                  (if j = 0 then 0 else formalEuler S (c₀ true μ (j - 1)) x -
                    (((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ)) *
                      c₀ true μ (j - 1) x)) /
                  ((additiveImbalance S μ : ℂ) *
                    (1 + formalProfiles S x (Fin.last S.slow.count)))) U
            by_cases himb : additiveImbalance S μ = 0
            · simpa [himb] using
                (analyticOnNhd_const (𝕜 := ℂ) (s := U) (v := (0 : ℂ)))
            · have hquot := AnalyticOnNhd.div hnum hdenAnalytic (hdenNe himb)
              simpa [himb] using hquot
        have hcompEq (x : AdditiveBSlowArguments S) (hx : x ∈ U) :
            residualFormalComposition S (residualFormalCoeffs S) μ j x =
              residualFormalComposition S c₀ μ j x := by
          change (ringCompositionCoefficient
              (fun α => Polynomial.C (residualFormalTaylor S x α))
              (fun ν => formalSlowPolynomial
                (fun i => residualFormalCoeffs S true ν i x) j) μ).coeff j =
            (ringCompositionCoefficient
              (fun α => Polynomial.C (residualFormalTaylor S x α))
              (fun ν => formalSlowPolynomial (fun i => c₀ true ν i x) j) μ).coeff j
          apply congrArg (fun p : Polynomial ℂ => p.coeff j)
          apply ringCompositionCoefficient_congr
            (fun α => Polynomial.C (residualFormalTaylor S x α))
            (fun ν => formalSlowPolynomial
              (fun i => residualFormalCoeffs S true ν i x) j)
            (fun ν => formalSlowPolynomial (fun i => c₀ true ν i x) j) μ
          · intro α hα
            simp [residualFormalTaylor_pure S x hx α hα]
          · exact formalSlowPolynomial_eq_zero (j := j) (fun i hi =>
              congrFun (hzeroT i) x)
          · exact formalSlowPolynomial_eq_zero (j := j) (fun i hi =>
              congrFun (hc₀zeroT i) x)
          · intro ν hν
            apply formalSlowPolynomial_congr
            intro i hi
            exact (congrFun (hc₀_eq_low true ν (hdegree_lt_N ν hν) i hi) x).symm
        have hdriftEq (x : AdditiveBSlowArguments S) (hx : x ∈ U) :
            residualFormalDrift S (residualFormalCoeffs S) μ j x =
              residualFormalDrift S c₀ μ j x := by
          let a : AdditiveFastIndex S → Polynomial ℂ := fun ν =>
            formalSlowPolynomial
              (fun i => formalStateDeriv S (residualFormalCoeffs S true ν i) x) j
          let a₀ : AdditiveFastIndex S → Polynomial ℂ := fun ν =>
            formalSlowPolynomial (fun i => formalStateDeriv S (c₀ true ν i) x) j
          let b : AdditiveFastIndex S → Polynomial ℂ := fun ν =>
            formalSlowPolynomial (fun i => residualFormalCoeffs S false ν i x) j
          let b₀ : AdditiveFastIndex S → Polynomial ℂ := fun ν =>
            formalSlowPolynomial (fun i => c₀ false ν i x) j
          change (ringConvolutionCoefficient a b μ).coeff j =
            (ringConvolutionCoefficient a₀ b₀ μ).coeff j
          apply congrArg (fun p : Polynomial ℂ => p.coeff j)
          apply ringConvolutionCoefficient_congr a a₀ b b₀ μ
          · exact formalSlowPolynomial_eq_zero (j := j) (fun i hi =>
                congrFun (hderivZeroT i) x)
          · exact formalSlowPolynomial_eq_zero (j := j) (fun i hi =>
                congrFun (hc₀derivZeroT i) x)
          · exact formalSlowPolynomial_eq_zero (j := j) (fun i hi =>
                congrFun (hzeroD i) x)
          · exact formalSlowPolynomial_eq_zero (j := j) (fun i hi =>
                congrFun (hc₀zeroD i) x)
          · intro ν hν
            apply formalSlowPolynomial_congr
            intro i hi
            exact congrFun (congrArg (formalStateDeriv S)
              (hc₀_eq_low true ν (hdegree_lt_N ν hν) i hi)).symm x
          · intro ν hν
            apply formalSlowPolynomial_congr
            intro i hi
            exact (congrFun (hc₀_eq_low false ν (hdegree_lt_N ν hν) i hi) x).symm
        have hnextEq : ∀ x ∈ U,
            residualFormalNext S (residualFormalCoeffs S) k μ j x =
              residualFormalNext S c₀ k μ j x := by
          intro x hx
          cases k with
          | false =>
            by_cases hcond : additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ
            · simp [residualFormalNext, hcond, hcompEq x hx]
            · simp [residualFormalNext, hcond]
          | true =>
            by_cases himb : additiveImbalance S μ = 0
            · simp [residualFormalNext, himb]
            · by_cases hj : j = 0
              · have hcomp0 : residualFormalComposition S (residualFormalCoeffs S) μ 0 x =
                    residualFormalComposition S c₀ μ 0 x := by
                  simpa [hj] using hcompEq x hx
                have hdrift0 : residualFormalDrift S (residualFormalCoeffs S) μ 0 x =
                    residualFormalDrift S c₀ μ 0 x := by
                  simpa [hj] using hdriftEq x hx
                simp [residualFormalNext, himb, hj, hcomp0, hdrift0]
              · have hprevlt : j - 1 < j :=
                  Nat.sub_lt (Nat.pos_of_ne_zero hj) (by decide)
                have hprev := hc₀_eq_lt true μ (j - 1) hprevlt
                have hprevx := congrFun hprev x
                have hEuler : formalEuler S
                    (residualFormalCoeffs S true μ (j - 1)) x =
                    formalEuler S (c₀ true μ (j - 1)) x := by
                  rw [← hprev]
                simp [residualFormalNext, himb, hj, hcompEq x hx, hdriftEq x hx,
                  hprevx, hEuler]
        have hcoeffEq (x : AdditiveBSlowArguments S) (hx : x ∈ U) :
            residualFormalCoeffs S k μ j x = residualFormalNext S c₀ k μ j x := by
          calc
            residualFormalCoeffs S k μ j x =
                residualFormalNext S (residualFormalCoeffs S) k μ j x :=
              residualFormalCoeffs_eq_next S k μ j x hx
            _ = residualFormalNext S c₀ k μ j x := hnextEq x hx
        exact AnalyticOnNhd.congr hUopen hnextAnalytic (fun x hx => (hcoeffEq x hx).symm)
  exact hP j (additiveFastDegree μ) μ rfl kind

end Hilbert16.AdditiveB
