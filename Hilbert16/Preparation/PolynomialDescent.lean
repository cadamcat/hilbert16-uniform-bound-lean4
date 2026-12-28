import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Analysis.Complex.Basic
/-!
# Real descent of complex polynomials

A complex polynomial fixed by coefficientwise conjugation is the image
of a unique real polynomial.
-/

namespace Hilbert16.Preparation

/-- Conjugation-fixed complex polynomials descend uniquely to real coefficients. -/
theorem existsUnique_realPolynomial_of_conj {P : Polynomial ℂ}
    (hP : P.map (starRingEnd ℂ) = P) :
    ∃! Q : Polynomial ℝ, Q.map Complex.ofRealHom = P := by
  have hcoeff : ∀ k : ℕ, P.coeff k ∈ Set.range Complex.ofRealHom := by
    intro k
    have hstar : (starRingEnd ℂ) (P.coeff k) = P.coeff k := by
      simpa only [Polynomial.coeff_map] using
        congrArg (fun Q : Polynomial ℂ => Q.coeff k) hP
    refine ⟨(P.coeff k).re, ?_⟩
    change ((P.coeff k).re : ℂ) = P.coeff k
    apply Complex.ext
    · rfl
    · simpa using (Complex.conj_eq_iff_im.mp hstar).symm
  obtain ⟨Q, hQ⟩ := (Polynomial.mem_lifts (f := Complex.ofRealHom) P).mp
    ((Polynomial.lifts_iff_coeff_lifts (f := Complex.ofRealHom) P).mpr hcoeff)
  refine ⟨Q, hQ, ?_⟩
  intro R hR
  exact Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    (hR.trans hQ.symm)

end Hilbert16.Preparation
