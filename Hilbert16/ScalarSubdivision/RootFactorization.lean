import Mathlib.Algebra.BigOperators.Fin
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ComplexRootGraphs
import Hilbert16.ScalarSubdivision.ComplexRoots
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.RootBranches
/-! # Exact polynomial factorizations using analytic root branches -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

/-- Repetition in the branch tuple retains every root multiplicity.
Source: 09-subdivision.tex:158–170. -/
theorem exists_rootBranch_factorization {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (G : ComplexAnalyticRootGraphs f) (p : Space n) (hp : p ∈ polynomialNonzeroBase f) :
    ∃ q : ℕ, q = (fiberPolynomial f p).natDegree ∧ q ≤ f.totalDegree ∧
      ∃ branch : Fin q → Fin G.count,
        (∀ i, p ∈ G.base (branch i)) ∧
        (fiberPolynomial f p).map Complex.ofRealHom =
          Polynomial.C ((fiberPolynomial f p).leadingCoeff : ℂ) *
            ∏ i, (Polynomial.X - Polynomial.C (G.value (branch i) p)) := by
  classical
  let P := (fiberPolynomial f p).map Complex.ofRealHom
  let roots := P.roots.toList
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hp
  have hdegree : roots.length = (fiberPolynomial f p).natDegree := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree,
      Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
  have hroot (i : Fin roots.length) :
      MvPolynomial.eval₂ Complex.ofRealHom
        (Fin.snoc (fun j => (p j : ℂ)) (roots.get i)) f = 0 := by
    have hm : roots.get i ∈ P.roots :=
      Multiset.mem_toList.mp (List.get_mem roots i)
    have heval := (Polynomial.mem_roots hP).mp hm
    simpa only [Polynomial.IsRoot, P, Polynomial.eval_map, eval₂_fiberPolynomial_complex]
      using heval
  choose branch hbase hvalue using fun i => G.covers_value p hp (roots.get i) (hroot i)
  refine ⟨roots.length, hdegree, hdegree.trans_le (natDegree_fiberPolynomial_le f p),
    branch, hbase, ?_⟩
  have hprod :
      ∏ i, (Polynomial.X - Polynomial.C (G.value (branch i) p)) =
        (P.roots.map (fun z => Polynomial.X - Polynomial.C z)).prod := by
    simp_rw [← hvalue]
    have hlist : List.ofFn (fun i => Polynomial.X - Polynomial.C (roots.get i)) =
        roots.map (fun z => Polynomial.X - Polynomial.C z) := by
      rw [List.ofFn_comp' roots.get (fun z => Polynomial.X - Polynomial.C z),
        List.ofFn_get]
    rw [← List.prod_ofFn, hlist, ← Multiset.prod_coe, ← Multiset.map_coe,
      Multiset.coe_toList]
  rw [hprod]
  simpa [P, Polynomial.leadingCoeff_map] using (IsAlgClosed.splits P).eq_prod_roots

/-- There are finitely many degree and branch-tuple choices. -/
abbrev RootFactorizationIndex {n : ℕ} {f : MvPolynomial (Fin (n + 1)) ℝ}
    (G : ComplexAnalyticRootGraphs f) :=
  (q : Fin (f.totalDegree + 1)) × (Fin q.val → Fin G.count)

def rootFactorizationBase {n : ℕ} {f : MvPolynomial (Fin (n + 1)) ℝ}
    (G : ComplexAnalyticRootGraphs f) (j : RootFactorizationIndex G) : Set (Space n) :=
  {p | p ∈ polynomialNonzeroBase f ∧
    j.1.val = (fiberPolynomial f p).natDegree ∧
    (∀ i, p ∈ G.base (j.2 i)) ∧
    (fiberPolynomial f p).map Complex.ofRealHom =
      Polynomial.C ((fiberPolynomial f p).leadingCoeff : ℂ) *
        ∏ i, (Polynomial.X - Polynomial.C (G.value (j.2 i) p))}

theorem rootFactorizationBase_cover {n : ℕ} {f : MvPolynomial (Fin (n + 1)) ℝ}
    (G : ComplexAnalyticRootGraphs f) (p : Space n) :
    p ∈ polynomialNonzeroBase f ↔ ∃ j : RootFactorizationIndex G,
      p ∈ rootFactorizationBase G j := by
  constructor
  · intro hp
    obtain ⟨q, hq, hbound, branch, hbase, hfactor⟩ :=
      exists_rootBranch_factorization f G p hp
    exact ⟨⟨⟨q, Nat.lt_succ_of_le hbound⟩, branch⟩, hp, hq, hbase, hfactor⟩
  · rintro ⟨j, hj⟩
    exact hj.1

theorem rootFactorizationBase_branch_analytic {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℝ} (G : ComplexAnalyticRootGraphs f)
    (j : RootFactorizationIndex G) (i : Fin j.1.val) :
    AnalyticOn ℝ (G.value (j.2 i)) (rootFactorizationBase G j) :=
  (G.value_analytic (j.2 i)).mono (fun _ hp => hp.2.2.1 i)

theorem rootFactorizationBase_eval {n : ℕ} {f : MvPolynomial (Fin (n + 1)) ℝ}
    (G : ComplexAnalyticRootGraphs f) (j : RootFactorizationIndex G)
    (p : Space n) (hp : p ∈ rootFactorizationBase G j) (z : ℂ) :
    MvPolynomial.eval₂ Complex.ofRealHom (Fin.snoc (fun i => (p i : ℂ)) z) f =
      ((fiberPolynomial f p).leadingCoeff : ℂ) * ∏ i, (z - G.value (j.2 i) p) := by
  rw [← eval₂_fiberPolynomial_complex, ← Polynomial.eval_map, hp.2.2.2]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  congr 1
  exact (map_prod (Polynomial.evalRingHom z) _ _).trans (by simp)

#print axioms exists_rootBranch_factorization
#print axioms rootFactorizationBase_cover
#print axioms rootFactorizationBase_eval

end Hilbert16.ScalarSubdivision
