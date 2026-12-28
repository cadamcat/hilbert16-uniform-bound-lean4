import Hilbert16.Preparation.ComplexPreparation
import Hilbert16.Preparation.RealPolynomialFamily
import Hilbert16.Preparation.RegularComplexification
import Hilbert16.Preparation.RegularPreparationDescent
import Hilbert16.Preparation.Statements
/-!
# Real analytic Weierstrass preparation

A real analytic germ of finite order on its distinguished coordinate axis
is a monic polynomial with real analytic parameter coefficients times a
nonvanishing real analytic unit. The base polynomial is the corresponding
pure coordinate power.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- A regular real analytic germ admits a normalized monic polynomial and an analytic unit. -/
theorem AnalyticAt.exists_real_preparation {n d : ℕ}
    {f : Space (n + 1) → ℝ} (hf : AnalyticAt ℝ f 0)
    (horder : analyticOrderAt (fun t : ℝ => f (Fin.snoc (0 : Space n) t)) 0 =
      (d : ℕ∞)) :
    ∃ (P : Space n → Polynomial ℝ) (u : Space n × ℝ → ℝ),
      P 0 = Polynomial.X ^ d ∧
      (∀ k, AnalyticAt ℝ (fun x => (P x).coeff k) 0) ∧
      (∀ᶠ x in 𝓝 (0 : Space n), (P x).Monic ∧ (P x).natDegree = d) ∧
      AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : Space n × ℝ),
        u z ≠ 0 ∧ f (Fin.snoc z.1 z.2) = (P z.1).eval z.2 * u z := by
  obtain ⟨F, hF, hext, hForder⟩ :=
    AnalyticAt.exists_regular_complexification hf horder
  obtain ⟨r, A, W, U, hr, hA, hA0, _, hW, hcoeff, _, hU, hUnz, hfactor⟩ :=
    AnalyticAt.exists_normalized_complex_preparation hF hForder
  let S : Space n × ℝ →L[ℝ] Space (n + 1) :=
    ContinuousLinearMap.pi
      (Fin.snoc (fun j : Fin n =>
        (ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (Space n) ℝ))
        (ContinuousLinearMap.snd ℝ (Space n) ℝ))
  have hS (z : Space n × ℝ) : S z = Fin.snoc z.1 z.2 := by
    ext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [S, ContinuousLinearMap.pi_apply]
    · simp [S, ContinuousLinearMap.pi_apply]
  have hStend : Tendsto S (𝓝 (0 : Space n × ℝ)) (𝓝 (0 : Space (n + 1))) := by
    simpa only [map_zero] using S.continuous.tendsto (0 : Space n × ℝ)
  have hextR : ∀ᶠ z in 𝓝 (0 : Space n × ℝ),
      F ((fun j => (z.1 j : ℂ)), (z.2 : ℂ)) = (f (Fin.snoc z.1 z.2) : ℂ) := by
    filter_upwards [hStend.eventually hext] with z hz
    simpa only [hS, Fin.snoc_castSucc, Fin.snoc_last] using hz
  have hconj : ∀ᶠ x : Space n in 𝓝 0,
      (W (fun j => (x j : ℂ))).map (starRingEnd ℂ) =
        W (fun j => (x j : ℂ)) :=
    prepared_family_fixed_by_conj_of_real_slice hr hA hA0
      (fun a ha => ⟨(hW a ha).1, (hW a ha).2.2⟩) hU hUnz hfactor hextR
  let C : Space n →L[ℝ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi (fun j => Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ))
  have hCtend : Tendsto C (𝓝 (0 : Space n)) (𝓝 (0 : Fin n → ℂ)) := by
    simpa only [map_zero] using C.continuous.tendsto (0 : Space n)
  have hCA : ∀ᶠ x : Space n in 𝓝 0, C x ∈ A :=
    hCtend.eventually (hA.mem_nhds hA0)
  have hmonic : ∀ᶠ x : Space n in 𝓝 0,
      (W (fun j => (x j : ℂ))).Monic ∧
        (W (fun j => (x j : ℂ))).natDegree = d := by
    filter_upwards [hCA] with x hx
    exact ⟨(hW (C x) hx).1, (hW (C x) hx).2.1⟩
  have hprod0 : (0 : (Fin n → ℂ) × ℂ) ∈ A ×ˢ Metric.ball 0 r :=
    ⟨hA0, Metric.mem_ball_self hr⟩
  have hnbhd : ∀ᶠ z : (Fin n → ℂ) × ℂ in 𝓝 0,
      z ∈ A ×ˢ Metric.ball (0 : ℂ) r :=
    (hA.prod Metric.isOpen_ball).mem_nhds hprod0
  have hfactor0 : ∀ᶠ z in 𝓝 (0 : (Fin n → ℂ) × ℂ),
      F z = (W z.1).eval z.2 * U z := by
    filter_upwards [hnbhd] with z hz
    exact hfactor hz
  exact real_preparation_of_regular_complex_factorization
    (fun k => hcoeff k 0 hA0) hconj hmonic (hU 0 hprod0) (hUnz 0 hprod0)
    hfactor0 hextR hForder

end Hilbert16.Preparation
