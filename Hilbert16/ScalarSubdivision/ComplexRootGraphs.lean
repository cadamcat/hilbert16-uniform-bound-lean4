import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticGraphs
import Hilbert16.ScalarSubdivision.ComplexRoots
import Hilbert16.ScalarSubdivision.PolynomialRoots
/-! # Analytic real and imaginary branches of complex polynomial roots -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

theorem complexRootRelation_realProjection_finite_fibers {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℝ) (p : Space n) :
    {u : ℝ | ∃ v : ℝ, Fin.snoc (Fin.snoc p u) v ∈ complexRootRelation f}.Finite := by
  classical
  by_cases hp : p ∈ polynomialNonzeroBase f
  · apply ((finite_complexFiberRoots f p hp).image Complex.re).subset
    intro u hu
    obtain ⟨v, hv⟩ := hu
    refine ⟨(u : ℂ) + (v : ℂ) * Complex.I,
      ((mem_complexRootRelation_snoc f p u v).mp hv).2, ?_⟩
    simp
  · have heq : {u : ℝ | ∃ v : ℝ,
        Fin.snoc (Fin.snoc p u) v ∈ complexRootRelation f} = ∅ := by
      ext u
      simp only [mem_setOf_eq, mem_complexRootRelation_snoc, hp, false_and,
        exists_false, mem_empty_iff_false]
    rw [heq]
    exact finite_empty

/-- A two-level analytic graph representation preserves the actual real and
imaginary root coordinates on the same branch.
Source: 09-subdivision.tex:158–170. -/
structure ComplexAnalyticRootGraphs {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) where
  count : ℕ
  base : Fin count → Set (Space n)
  baseCell : ∀ j, IsAnalyticCell (base j)
  realPart : Fin count → Space n → ℝ
  real_definable : ∀ j, GloballySubanalyticOn (base j) (realPart j)
  real_analytic : ∀ j, AnalyticOn ℝ (realPart j) (base j)
  imaginaryPart : Fin count → Space (n + 1) → ℝ
  imaginary_definable : ∀ j, GloballySubanalyticOn
    {q : Space (n + 1) | Fin.init q ∈ base j ∧ q (Fin.last n) = realPart j (Fin.init q)}
    (imaginaryPart j)
  imaginary_analytic : ∀ j, AnalyticOn ℝ (imaginaryPart j)
    {q : Space (n + 1) | Fin.init q ∈ base j ∧ q (Fin.last n) = realPart j (Fin.init q)}
  covers : ∀ p u v, Fin.snoc (Fin.snoc p u) v ∈ complexRootRelation f ↔
    ∃ j, p ∈ base j ∧ u = realPart j p ∧ v = imaginaryPart j (Fin.snoc p u)

theorem complexPolynomialRootGraphs {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) :
    Nonempty (ComplexAnalyticRootGraphs f) := by
  classical
  obtain ⟨G⟩ := complexPolynomialImaginaryRootGraphs f
  have hfinite (j : Fin G.count) (p : Space n) :
      {u : ℝ | Fin.snoc p u ∈ G.base j}.Finite := by
    apply (complexRootRelation_realProjection_finite_fibers f p).subset
    intro u hu
    refine ⟨G.function j (Fin.snoc p u), ?_⟩
    exact (G.covers (Fin.snoc p u) _).mpr ⟨j, hu, rfl⟩
  let H : (j : Fin G.count) → AnalyticCellGraph (G.base j) := fun j =>
    Classical.choice (analyticCell_graph_of_finite_fibers (G.baseCell j) (hfinite j))
  refine ⟨{
    count := G.count
    base := fun j => (H j).base
    baseCell := fun j => (H j).baseCell
    realPart := fun j => (H j).function
    real_definable := fun j => (H j).definable
    real_analytic := fun j => (H j).analytic
    imaginaryPart := G.function
    imaginary_definable := ?_
    imaginary_analytic := ?_
    covers := ?_ }⟩
  · intro j
    rw [← (H j).identity]
    exact G.definable j
  · intro j
    rw [← (H j).identity]
    exact G.analytic j
  · intro p u v
    rw [G.covers]
    constructor
    · rintro ⟨j, hj, hv⟩
      have hreal : p ∈ (H j).base ∧ u = (H j).function p := by
        rw [(H j).identity] at hj
        simpa only [mem_setOf_eq, Fin.init_snoc, Fin.snoc_last] using hj
      exact ⟨j, hreal.1, hreal.2, hv⟩
    · rintro ⟨j, hp, hu, hv⟩
      refine ⟨j, ?_, hv⟩
      rw [(H j).identity]
      simpa only [mem_setOf_eq, Fin.init_snoc, Fin.snoc_last] using And.intro hp hu

#print axioms complexRootRelation_realProjection_finite_fibers
#print axioms complexPolynomialRootGraphs

end Hilbert16.ScalarSubdivision
