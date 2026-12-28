import Hilbert16.Blueprint.Interfaces.AnalyticCellRefinement
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ComplexRootGraphs
import Hilbert16.ScalarSubdivision.ComplexRoots
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.FactorizationStrata
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.RootBranches
import Hilbert16.ScalarSubdivision.RootFactorization
/-! # Analytic pole tuples with exact multiplicities on regular bases -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

/-- A finite analytic cover of all nonzero polynomial fibers. Each fixed
tuple contains every pole with its full multiplicity.
Source: 09-subdivision.tex:158–170. -/
structure RegularPolynomialFactorizations {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℝ) where
  count : ℕ
  base : Fin count → Set (Space n)
  baseCell : ∀ j, IsAnalyticCell (base j)
  baseDefinable : ∀ j, GloballySubanalytic (base j)
  degree : Fin count → ℕ
  degree_bounded : ∀ j, degree j ≤ f.totalDegree
  degree_actual : ∀ j p, p ∈ base j → degree j = (fiberPolynomial f p).natDegree
  nonzero : ∀ j p, p ∈ base j → fiberPolynomial f p ≠ 0
  pole : (j : Fin count) → Fin (degree j) → Space n → ℂ
  pole_real_definable : ∀ j i, GloballySubanalyticOn (base j) (fun p => (pole j i p).re)
  pole_imaginary_definable : ∀ j i,
    GloballySubanalyticOn (base j) (fun p => (pole j i p).im)
  pole_analytic : ∀ j i, AnalyticOn ℝ (pole j i) (base j)
  factorization : ∀ j p, p ∈ base j →
    (fiberPolynomial f p).map Complex.ofRealHom =
      Polynomial.C ((fiberPolynomial f p).leadingCoeff : ℂ) *
        ∏ i, (Polynomial.X - Polynomial.C (pole j i p))
  covers : ∀ p, p ∈ polynomialNonzeroBase f ↔ ∃ j, p ∈ base j

theorem regularPolynomialFactorizations_of_refinement (hRefine : AnalyticCellRefinement)
    {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) (G : ComplexAnalyticRootGraphs f) :
    Nonempty (RegularPolynomialFactorizations f) := by
  classical
  let e := Fintype.equivFin (RootFactorizationIndex G)
  obtain ⟨D, hcompat, _⟩ := hRefine n (Fintype.card (RootFactorizationIndex G)) 0
    (fun k => rootFactorizationBase G (e.symm k)) (fun j => Fin.elim0 j)
    (fun k => rootFactorizationBase_definable G (e.symm k)) (fun j => Fin.elim0 j)
  let I := {ij : Fin D.count × RootFactorizationIndex G //
    D.cell ij.1 ⊆ rootFactorizationBase G ij.2}
  let enum := Fintype.equivFin I
  let cell (j : Fin (Fintype.card I)) := (enum.symm j).val.1
  let index (j : Fin (Fintype.card I)) := (enum.symm j).val.2
  have hsub (j : Fin (Fintype.card I)) :
      D.cell (cell j) ⊆ rootFactorizationBase G (index j) := (enum.symm j).property
  refine ⟨{
    count := Fintype.card I
    base := fun j => D.cell (cell j)
    baseCell := fun j => D.analyticCell (cell j)
    baseDefinable := fun j => D.definableCell (cell j)
    degree := fun j => (index j).1.val
    degree_bounded := fun j => Nat.le_of_lt_succ (index j).1.isLt
    degree_actual := fun j p hp => (hsub j hp).2.1
    nonzero := fun j p hp => (hsub j hp).1
    pole := fun j i => G.value ((index j).2 i)
    pole_real_definable := ?_
    pole_imaginary_definable := ?_
    pole_analytic := ?_
    factorization := fun j p hp => (hsub j hp).2.2.2
    covers := ?_ }⟩
  · intro j i
    exact globallySubanalyticOn_mono (G.value_re_definable ((index j).2 i))
      (D.definableCell (cell j)) (fun _ hp => (hsub j hp).2.2.1 i)
  · intro j i
    exact globallySubanalyticOn_mono (G.value_im_definable ((index j).2 i))
      (D.definableCell (cell j)) (fun _ hp => (hsub j hp).2.2.1 i)
  · intro j i
    exact (G.value_analytic ((index j).2 i)).mono (fun _ hp => (hsub j hp).2.2.1 i)
  · intro p
    constructor
    · intro hp
      obtain ⟨k, hk⟩ := (rootFactorizationBase_cover G p).mp hp
      obtain ⟨c, hc⟩ := (D.cover p).mp (mem_univ p)
      have hcsub : D.cell c ⊆ rootFactorizationBase G k := by
        have h := hcompat c (e k)
        simp only [e.symm_apply_apply] at h
        rcases h with h | h
        · exact h
        · exact False.elim (disjoint_left.mp h hc hk)
      let ij : I := ⟨(c, k), hcsub⟩
      refine ⟨enum ij, ?_⟩
      change p ∈ D.cell ((enum.symm (enum ij)).val.1)
      simpa only [enum.symm_apply_apply] using hc
    · rintro ⟨j, hj⟩
      exact (hsub j hj).1

theorem regularPolynomialFactorizations {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) :
    Nonempty (RegularPolynomialFactorizations f) := by
  obtain ⟨G⟩ := complexPolynomialRootGraphs f
  exact regularPolynomialFactorizations_of_refinement
    Hilbert16.Blueprint.Packages.analytic_cell_refinement f G

theorem RegularPolynomialFactorizations.eval {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℝ} (F : RegularPolynomialFactorizations f)
    (j : Fin F.count) (p : Space n) (hp : p ∈ F.base j) (z : ℂ) :
    MvPolynomial.eval₂ Complex.ofRealHom (Fin.snoc (fun i => (p i : ℂ)) z) f =
      ((fiberPolynomial f p).leadingCoeff : ℂ) * ∏ i, (z - F.pole j i p) := by
  rw [← eval₂_fiberPolynomial_complex, ← Polynomial.eval_map, F.factorization j p hp]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  congr 1
  exact (map_prod (Polynomial.evalRingHom z) _ _).trans (by simp)

#print axioms regularPolynomialFactorizations_of_refinement
#print axioms regularPolynomialFactorizations
#print axioms RegularPolynomialFactorizations.eval

end Hilbert16.ScalarSubdivision
