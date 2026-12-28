import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ComplexRootGraphs
import Hilbert16.ScalarSubdivision.ComplexRoots
import Hilbert16.ScalarSubdivision.GraphComposition
import Hilbert16.ScalarSubdivision.PolynomialRoots
/-! # Complex analytic branches of polynomial roots -/

noncomputable section

namespace Hilbert16.ScalarSubdivision.ComplexAnalyticRootGraphs

open Set Hilbert16.Preparation

variable {n : ℕ} {f : MvPolynomial (Fin (n + 1)) ℝ} (G : ComplexAnalyticRootGraphs f)

def value (j : Fin G.count) (p : Space n) : ℂ :=
  (G.realPart j p : ℂ) + (G.imaginaryPart j (Fin.snoc p (G.realPart j p)) : ℂ) * Complex.I

theorem value_re (j : Fin G.count) (p : Space n) :
    (G.value j p).re = G.realPart j p := by simp [value]

theorem value_im (j : Fin G.count) (p : Space n) :
    (G.value j p).im = G.imaginaryPart j (Fin.snoc p (G.realPart j p)) := by simp [value]

theorem value_re_definable (j : Fin G.count) :
    GloballySubanalyticOn (G.base j) (fun p => (G.value j p).re) := by
  simpa only [value_re] using G.real_definable j

theorem value_im_definable (j : Fin G.count) :
    GloballySubanalyticOn (G.base j) (fun p => (G.value j p).im) := by
  simpa only [value_im] using globallySubanalyticOn_snoc_comp
    (G.realPart j) (G.imaginaryPart j) (G.imaginary_definable j)

theorem value_analytic (j : Fin G.count) : AnalyticOn ℝ (G.value j) (G.base j) := by
  have him := analyticOn_snoc_comp (G.real_analytic j) (G.imaginary_analytic j)
  have hre' : AnalyticOn ℝ (fun p => (G.realPart j p : ℂ)) (G.base j) := by
    intro p hp
    exact (Complex.ofRealCLM.analyticAt _).comp_analyticWithinAt (G.real_analytic j p hp)
  have him' : AnalyticOn ℝ
      (fun p => (G.imaginaryPart j (Fin.snoc p (G.realPart j p)) : ℂ)) (G.base j) := by
    intro p hp
    exact (Complex.ofRealCLM.analyticAt _).comp_analyticWithinAt (him p hp)
  exact hre'.add (him'.mul analyticOn_const)

theorem value_isRoot (j : Fin G.count) (p : Space n) (hp : p ∈ G.base j) :
    MvPolynomial.eval₂ Complex.ofRealHom
      (Fin.snoc (fun i => (p i : ℂ)) (G.value j p)) f = 0 := by
  have hm := (G.covers p (G.realPart j p)
    (G.imaginaryPart j (Fin.snoc p (G.realPart j p)))).mpr ⟨j, hp, rfl, rfl⟩
  exact ((mem_complexRootRelation_snoc f p _ _).mp hm).2

theorem covers_value (p : Space n) (hp : p ∈ polynomialNonzeroBase f) (z : ℂ)
    (hz : MvPolynomial.eval₂ Complex.ofRealHom (Fin.snoc (fun i => (p i : ℂ)) z) f = 0) :
    ∃ j, p ∈ G.base j ∧ z = G.value j p := by
  have hm := (mem_complexRootRelation_snoc f p z.re z.im).mpr
    ⟨hp, by simpa only [Complex.re_add_im] using hz⟩
  obtain ⟨j, hj, hRe, hIm⟩ := (G.covers p z.re z.im).mp hm
  refine ⟨j, hj, ?_⟩
  apply Complex.ext
  · simpa only [value_re] using hRe
  · rw [hRe] at hIm
    simpa only [value_im] using hIm

#print axioms value_im_definable
#print axioms value_analytic
#print axioms covers_value

end Hilbert16.ScalarSubdivision.ComplexAnalyticRootGraphs
