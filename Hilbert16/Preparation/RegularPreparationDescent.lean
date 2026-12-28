import Hilbert16.Preparation.RealPreparationDescent
import Hilbert16.Preparation.Statements
import Hilbert16.Preparation.UnitFactorNormalization
/-!
# Real preparation from a regular complex factorization

Finite vanishing order on the coordinate axis normalizes the base polynomial
of a holomorphic unit factorization. Conjugation symmetry then gives a real
polynomial factor with real analytic coefficients and a real analytic unit.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- Descend a regular holomorphic factorization with conjugation-symmetric polynomial data. -/
theorem real_preparation_of_regular_complex_factorization {n d : ℕ}
    {W : (Fin n → ℂ) → Polynomial ℂ}
    {F U : ((Fin n → ℂ) × ℂ) → ℂ} {f : Space n × ℝ → ℝ}
    (hW : ∀ k, AnalyticAt ℂ (fun z => (W z).coeff k) 0)
    (hconj : ∀ᶠ x : Space n in 𝓝 0,
      (W (fun j => (x j : ℂ))).map (starRingEnd ℂ) =
        W (fun j => (x j : ℂ)))
    (hmonic : ∀ᶠ x : Space n in 𝓝 0,
      (W (fun j => (x j : ℂ))).Monic ∧
        (W (fun j => (x j : ℂ))).natDegree = d)
    (hU : AnalyticAt ℂ U 0) (hU0 : U 0 ≠ 0)
    (hfactor : ∀ᶠ z in 𝓝 (0 : (Fin n → ℂ) × ℂ),
      F z = (W z.1).eval z.2 * U z)
    (hext : ∀ᶠ z in 𝓝 (0 : Space n × ℝ),
      F ((fun j => (z.1 j : ℂ)), (z.2 : ℂ)) = (f z : ℂ))
    (horder : analyticOrderAt (fun t : ℂ => F (0, t)) 0 = (d : ℕ∞)) :
    ∃ (P : Space n → Polynomial ℝ) (u : Space n × ℝ → ℝ),
      P 0 = Polynomial.X ^ d ∧
      (∀ k, AnalyticAt ℝ (fun x => (P x).coeff k) 0) ∧
      (∀ᶠ x in 𝓝 (0 : Space n), (P x).Monic ∧ (P x).natDegree = d) ∧
      AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : Space n × ℝ),
        u z ≠ 0 ∧ f z = (P z.1).eval z.2 * u z := by
  have hzeroSlice : (fun j : Fin n => ((0 : Space n) j : ℂ)) =
      (0 : Fin n → ℂ) := by
    ext j
    simp
  have hmonic0 : (W 0).Monic ∧ (W 0).natDegree = d := by
    simpa only [hzeroSlice] using hmonic.self_of_nhds
  let A : ℂ →L[ℂ] ((Fin n → ℂ) × ℂ) :=
    ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ
  have hAtend : Tendsto A (𝓝 (0 : ℂ)) (𝓝 (0 : (Fin n → ℂ) × ℂ)) := by
    simpa only [map_zero] using A.continuous.tendsto (0 : ℂ)
  have haxisU : AnalyticAt ℂ (fun t : ℂ => U (0, t)) 0 :=
    hU.comp_of_eq (A.analyticAt 0) (map_zero A)
  have haxisFactor : (fun t : ℂ => F (0, t)) =ᶠ[𝓝 0]
      (fun t => (W 0).eval t * U (0, t)) := hAtend.eventually hfactor
  have hzero : W 0 = Polynomial.X ^ d :=
    monic_eq_X_pow_of_unit_factorization hmonic0.1 hmonic0.2 haxisU
      hU0 haxisFactor horder
  let C : Space n →L[ℝ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi (fun j => Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ))
  let J : Space n × ℝ →L[ℝ] ((Fin n → ℂ) × ℂ) :=
    C.prodMap Complex.ofRealCLM
  have hJ (z : Space n × ℝ) :
      J z = ((fun j => (z.1 j : ℂ)), (z.2 : ℂ)) := rfl
  have hJtend : Tendsto J (𝓝 (0 : Space n × ℝ))
      (𝓝 (0 : (Fin n → ℂ) × ℂ)) := by
    simpa only [map_zero] using J.continuous.tendsto (0 : Space n × ℝ)
  have hUr : AnalyticAt ℝ (fun z => U (J z)) 0 :=
    (hU.restrictScalars (𝕜 := ℝ)).comp_of_eq (J.analyticAt 0) (map_zero J)
  have hUr0 : U (J 0) ≠ 0 := by simpa only [map_zero] using hU0
  have hfactorR : ∀ᶠ z in 𝓝 (0 : Space n × ℝ),
      (f z : ℂ) = (W (fun j => (z.1 j : ℂ))).eval (z.2 : ℂ) * U (J z) := by
    filter_upwards [hext, hJtend.eventually hfactor] with z he hz
    rw [hJ] at hz ⊢
    exact he.symm.trans hz
  exact real_preparation_of_complex_factorization hW hconj hmonic hzero hUr hUr0
    hfactorR

end Hilbert16.Preparation
