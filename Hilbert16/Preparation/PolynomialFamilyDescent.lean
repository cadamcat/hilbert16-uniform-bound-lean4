import Hilbert16.Preparation.PolynomialDescent
import Hilbert16.Preparation.RealSlice
import Hilbert16.Preparation.Statements
/-!
# Real descent of analytic polynomial families

A complex polynomial family with holomorphic coefficients descends on the
real parameter slice when its polynomials are fixed by conjugation there.
The descended coefficient germs are real analytic.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- Conjugation symmetry on real parameters gives a family with real analytic coefficients. -/
theorem exists_realPolynomialFamily {n : ℕ}
    {W : (Fin n → ℂ) → Polynomial ℂ} {a : Space n}
    (hW : ∀ k, AnalyticAt ℂ (fun z => (W z).coeff k)
      (fun j => (a j : ℂ)))
    (hconj : ∀ᶠ x : Space n in 𝓝 a,
      (W (fun j => (x j : ℂ))).map (starRingEnd ℂ) =
        W (fun j => (x j : ℂ))) :
    ∃ w : Space n → Polynomial ℝ,
      (∀ᶠ x in 𝓝 a,
        (w x).map Complex.ofRealHom = W (fun j => (x j : ℂ))) ∧
      ∀ k, AnalyticAt ℝ (fun x => (w x).coeff k) a := by
  classical
  have hex (x : Space n) : ∃ P : Polynomial ℝ,
      ((W (fun j => (x j : ℂ))).map (starRingEnd ℂ) =
        W (fun j => (x j : ℂ))) →
      P.map Complex.ofRealHom = W (fun j => (x j : ℂ)) := by
    by_cases hx : (W (fun j => (x j : ℂ))).map (starRingEnd ℂ) =
        W (fun j => (x j : ℂ))
    · obtain ⟨P, hP, _⟩ := existsUnique_realPolynomial_of_conj hx
      exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  let w : Space n → Polynomial ℝ := fun x => Classical.choose (hex x)
  have hmap : ∀ᶠ x in 𝓝 a,
      (w x).map Complex.ofRealHom = W (fun j => (x j : ℂ)) := by
    filter_upwards [hconj] with x hx
    exact Classical.choose_spec (hex x) hx
  refine ⟨w, hmap, ?_⟩
  intro k
  apply (analyticAt_realPart_realSlice (hW k)).congr
  filter_upwards [hmap] with x hx
  have hc : ((w x).coeff k : ℂ) = (W (fun j => (x j : ℂ))).coeff k := by
    simpa only [Polynomial.coeff_map, Complex.ofRealHom_eq_coe] using
      congrArg (fun P : Polynomial ℂ => P.coeff k) hx
  simpa only [Complex.ofReal_re] using (congrArg Complex.re hc).symm

end Hilbert16.Preparation
