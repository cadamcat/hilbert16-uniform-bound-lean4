import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Hilbert16.Preparation.ParameterUnitDescent
import Hilbert16.Preparation.PolynomialFamilyDescent
import Hilbert16.Preparation.Statements
/-!
# Real preparation from complex factorization data

Conjugation-symmetric polynomial factors with holomorphic coefficients descend
to real analytic coefficients. Together with a complex-valued analytic unit,
they give a real analytic unit and a real polynomial factorization.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- Descend a normalized complex polynomial factorization to real preparation data. -/
theorem real_preparation_of_complex_factorization {n d : ℕ}
    {W : (Fin n → ℂ) → Polynomial ℂ} {U : Space n × ℝ → ℂ}
    {f : Space n × ℝ → ℝ}
    (hW : ∀ k, AnalyticAt ℂ (fun z => (W z).coeff k) 0)
    (hconj : ∀ᶠ x : Space n in 𝓝 0,
      (W (fun j => (x j : ℂ))).map (starRingEnd ℂ) =
        W (fun j => (x j : ℂ)))
    (hmonic : ∀ᶠ x : Space n in 𝓝 0,
      (W (fun j => (x j : ℂ))).Monic ∧
        (W (fun j => (x j : ℂ))).natDegree = d)
    (hzero : W 0 = Polynomial.X ^ d)
    (hU : AnalyticAt ℝ U 0) (hU0 : U 0 ≠ 0)
    (hfactor : ∀ᶠ z in 𝓝 (0 : Space n × ℝ),
      (f z : ℂ) = (W (fun j => (z.1 j : ℂ))).eval (z.2 : ℂ) * U z) :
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
  have hWr : ∀ k, AnalyticAt ℂ (fun z => (W z).coeff k)
      (fun j : Fin n => ((0 : Space n) j : ℂ)) := by
    intro k
    rw [hzeroSlice]
    exact hW k
  obtain ⟨P, hmap, hcoeff⟩ := exists_realPolynomialFamily hWr hconj
  have hmap0 : (P 0).map Complex.ofRealHom = W 0 := by
    exact hmap.self_of_nhds.trans (congrArg W hzeroSlice)
  have hPzero : P 0 = Polynomial.X ^ d := by
    apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    rw [hmap0, hzero]
    simp
  have hPmonic : ∀ᶠ x in 𝓝 (0 : Space n),
      (P x).Monic ∧ (P x).natDegree = d := by
    filter_upwards [hmap, hmonic] with x hx hm
    have hmm : ((P x).map Complex.ofRealHom).Monic := by
      rw [hx]
      exact hm.1
    refine ⟨Polynomial.monic_of_injective (f := Complex.ofRealHom)
      Complex.ofReal_injective hmm, ?_⟩
    calc
      (P x).natDegree = ((P x).map Complex.ofRealHom).natDegree :=
        (Polynomial.natDegree_map_eq_of_injective
          (f := Complex.ofRealHom) Complex.ofReal_injective (P x)).symm
      _ = d := by rw [hx]; exact hm.2
  have hP0 : P 0 ≠ 0 := hPmonic.self_of_nhds.1.ne_zero
  have hfst : Tendsto (Prod.fst : Space n × ℝ → Space n)
      (𝓝 0) (𝓝 0) := continuous_fst.tendsto (0 : Space n × ℝ)
  have hfactorP : ∀ᶠ z in 𝓝 (0 : Space n × ℝ),
      (f z : ℂ) = (((P z.1).eval z.2 : ℝ) : ℂ) * U z := by
    filter_upwards [hfactor, hfst.eventually hmap] with z hz hp
    have heval : (W (fun j => (z.1 j : ℂ))).eval (z.2 : ℂ) =
        (((P z.1).eval z.2 : ℝ) : ℂ) := by
      rw [← hp]
      simpa only [Complex.ofRealHom_eq_coe] using
        (Polynomial.eval_map_apply (p := P z.1) (f := Complex.ofRealHom) z.2)
    rw [heval] at hz
    exact hz
  obtain ⟨hu, hu0, hfactorR⟩ := real_unit_descent hP0 hU hU0 hfactorP
  exact ⟨P, fun z => (U z).re, hPzero, hcoeff, hPmonic, hu, hu0, hfactorR⟩

end Hilbert16.Preparation
