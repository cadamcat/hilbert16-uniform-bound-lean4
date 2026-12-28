import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.RegularPoles
/-! # Conjugation invariance of pole multisets with multiplicities -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

def poleTupleMultiset {q : ℕ} (poles : Fin q → ℂ) : Multiset ℂ :=
  Finset.univ.val.map poles

theorem realPolynomial_map_conjugate (Q : Polynomial ℝ) :
    (Q.map Complex.ofRealHom).map (starRingEnd ℂ) = Q.map Complex.ofRealHom := by
  rw [Polynomial.map_map]
  congr 1
  ext r
  simp

theorem realPolynomial_roots_conjugate (Q : Polynomial ℝ) :
    (Q.map Complex.ofRealHom).roots.map (starRingEnd ℂ) = (Q.map Complex.ofRealHom).roots := by
  rw [Polynomial.roots_map_of_injective_of_card_eq_natDegree
    (RingHom.injective (starRingEnd ℂ)) IsAlgClosed.card_roots_eq_natDegree,
    realPolynomial_map_conjugate]

theorem RegularPolynomialFactorizations.poleMultiset_roots {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℝ} (F : RegularPolynomialFactorizations f)
    (j : Fin F.count) (p : Space n) (hp : p ∈ F.base j) :
    ((fiberPolynomial f p).map Complex.ofRealHom).roots = poleTupleMultiset (fun k => F.pole j k p) := by
  have hlead : ((fiberPolynomial f p).leadingCoeff : ℂ) ≠ 0 := by
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr (F.nonzero j p hp)
  have hprod : (∏ k, (Polynomial.X - Polynomial.C (F.pole j k p))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => Polynomial.X_sub_C_ne_zero _)
  rw [F.factorization j p hp, Polynomial.roots_C_mul _ hlead, Polynomial.roots_prod _ _ hprod]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rfl

/-- Conjugation permutes every actual pole with its full multiplicity.
Source: 09-subdivision.tex:158–170,223–233. -/
theorem RegularPolynomialFactorizations.poleMultiset_conjugate {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℝ} (F : RegularPolynomialFactorizations f)
    (j : Fin F.count) (p : Space n) (hp : p ∈ F.base j) :
    (poleTupleMultiset (fun k => F.pole j k p)).map (starRingEnd ℂ) =
      poleTupleMultiset (fun k => F.pole j k p) := by
  rw [← F.poleMultiset_roots j p hp]
  exact realPolynomial_roots_conjugate _

#print axioms realPolynomial_roots_conjugate
#print axioms RegularPolynomialFactorizations.poleMultiset_roots
#print axioms RegularPolynomialFactorizations.poleMultiset_conjugate

end Hilbert16.ScalarSubdivision
