import Hilbert16.Blueprint.Interfaces.AnalyticCellRefinement
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticGraphs
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinablePolynomialCalculus
import Hilbert16.ScalarSubdivision.PolynomialFamilyEvaluation
import Hilbert16.ScalarSubdivision.RealRationalJetNumerators
import Hilbert16.ScalarSubdivision.RealRationalJetRegularity
/-! # All real regular critical roots of finite rational coefficient families -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

def rationalCriticalRootSet {n : ℕ} (C : Set (Space n))
    (N D : Space n → Polynomial ℝ) (k : ℕ) : Set (Space (n + 1)) :=
  {y | Fin.init y ∈ C ∧ (D (Fin.init y)).eval (y (Fin.last n)) ≠ 0 ∧
    (realRationalJetNumerator (N (Fin.init y)) (D (Fin.init y)) k).eval (y (Fin.last n)) = 0 ∧
    (realRationalJetNumerator (N (Fin.init y)) (D (Fin.init y)) (k + 1)).eval (y (Fin.last n)) ≠ 0}

theorem rationalCriticalRootSet_mem_iff {n : ℕ} (C : Set (Space n))
    (N D : Space n → Polynomial ℝ) (k : ℕ) (v : Space n) (t : ℝ) :
    Fin.snoc v t ∈ rationalCriticalRootSet C N D k ↔
      v ∈ C ∧ (D v).eval t ≠ 0 ∧
      iteratedDeriv k (fun s : ℝ => (N v).eval s / (D v).eval s) t = 0 ∧
      iteratedDeriv (k + 1) (fun s : ℝ => (N v).eval s / (D v).eval s) t ≠ 0 := by
  simp only [rationalCriticalRootSet, mem_setOf_eq, Fin.init_snoc, Fin.snoc_last]
  constructor
  · rintro ⟨hv, hD, hzero, hnext⟩
    refine ⟨hv, hD, ?_, ?_⟩
    · rw [real_rational_jet_formula _ _ k t hD, hzero, zero_div]
    · rw [real_rational_jet_formula _ _ (k + 1) t hD]
      exact div_ne_zero hnext (pow_ne_zero _ hD)
  · rintro ⟨hv, hD, hzero, hnext⟩
    refine ⟨hv, hD, ?_, ?_⟩
    · rw [real_rational_jet_formula _ _ k t hD] at hzero
      rcases div_eq_zero_iff.mp hzero with h | h
      · exact h
      · exact (pow_ne_zero _ hD h).elim
    · intro h
      apply hnext
      rw [real_rational_jet_formula _ _ (k + 1) t hD, h, zero_div]

/-- The full critical-root relation is definable on the original
coefficient base; no physical-coordinate-image restriction is imposed.
Source: 09-subdivision.tex:403–419,433–465. -/
theorem rationalCriticalRootSet_definable {n M q : ℕ} {C : Set (Space n)}
    {N D : Space n → Polynomial ℝ} (hC : GloballySubanalytic C)
    (hN : DefinablePolynomialFamily C N) (hD : DefinablePolynomialFamily C D)
    (hdegN : ∀ v, (N v).natDegree ≤ M) (hdegD : ∀ v, (D v).natDegree ≤ q) (k : ℕ) :
    GloballySubanalytic (rationalCriticalRootSet C N D k) := by
  let U : Set (Space (n + 1)) := {y | Fin.init y ∈ C}
  have hU : GloballySubanalytic U := by
    have hpre : GloballySubanalytic {y : Space (n + 1) | (fun j : Fin n => y j.castSucc) ∈ C} := by
      simpa only [MvPolynomial.eval_X] using hC.polynomialPreimage
        (fun j : Fin n => (MvPolynomial.X j.castSucc : MvPolynomial (Fin (n + 1)) ℝ))
    have hset : U = {y : Space (n + 1) | (fun j : Fin n => y j.castSucc) ∈ C} := by
      ext y
      rfl
    rw [hset]
    exact hpre
  have hx (j : Fin n) : GloballySubanalyticOn U (fun y => Fin.init y j) := by
    simpa only [MvPolynomial.eval_X, Fin.init] using
      globallySubanalytic_polynomialGraphOn hU (MvPolynomial.X j.castSucc)
  have hN' : DefinablePolynomialFamily U (fun y => N (Fin.init y)) :=
    hN.comp_tuple hU (fun j y => Fin.init y j) hx (fun _ hy => hy)
  have hD' : DefinablePolynomialFamily U (fun y => D (Fin.init y)) :=
    hD.comp_tuple hU (fun j y => Fin.init y j) hx (fun _ hy => hy)
  have ht : GloballySubanalyticOn U (fun y => y (Fin.last n)) := by
    simpa only [MvPolynomial.eval_X] using
      globallySubanalytic_polynomialGraphOn hU (MvPolynomial.X (Fin.last n))
  have hden := hD'.eval_at (fun y => hdegD (Fin.init y)) ht
  have hjet (j : ℕ) := (hN'.realRationalJetNumerator hU hD' j).eval_at
    (fun y => realRationalJetNumerator_degree _ _ (hdegN (Fin.init y)) (hdegD (Fin.init y)) j) ht
  have hzero {f : Space (n + 1) → ℝ} (hf : GloballySubanalyticOn U f) :
      GloballySubanalytic {y | y ∈ U ∧ f y = 0} := by
    simpa only [mem_setOf_eq, MvPolynomial.eval_X] using globallySubanalytic_definable_preimage hU
      (fun _ : Fin 1 => f) (fun _ => hf)
      (globallySubanalytic_polynomial_eq (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ))
  have h := ((hzero (hjet k)).inter (hzero hden).compl).inter (hzero (hjet (k + 1))).compl
  convert h using 1
  ext y
  simp only [rationalCriticalRootSet, mem_setOf_eq, mem_inter_iff, mem_compl_iff]
  change (_ ∧ _ ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ ¬(_ ∧ _)) ∧ ¬(_ ∧ _)
  tauto

theorem rationalCriticalRootSet_finite_fibers {n : ℕ} (C : Set (Space n))
    (N D : Space n → Polynomial ℝ) (k : ℕ) (v : Space n) :
    {t : ℝ | Fin.snoc v t ∈ rationalCriticalRootSet C N D k}.Finite := by
  by_cases hzero : realRationalJetNumerator (N v) (D v) k = 0
  · have hnext : realRationalJetNumerator (N v) (D v) (k + 1) = 0 := by
      simp only [realRationalJetNumerator, hzero, Polynomial.derivative_zero, zero_mul,
        mul_zero, sub_zero]
    have heq : {t : ℝ | Fin.snoc v t ∈ rationalCriticalRootSet C N D k} = ∅ := by
      ext t
      simp [rationalCriticalRootSet, hnext]
    rw [heq]
    exact finite_empty
  · apply (Polynomial.finite_setOfPred_isRoot hzero).subset
    intro t ht
    change (realRationalJetNumerator (N v) (D v) k).eval t = 0
    simpa only [Fin.init_snoc, Fin.snoc_last] using ht.2.2.1

theorem rationalCriticalRootGraphs_of_refinement (hRefine : AnalyticCellRefinement)
    {n M q : ℕ} {C : Set (Space n)} {N D : Space n → Polynomial ℝ}
    (hC : GloballySubanalytic C) (hN : DefinablePolynomialFamily C N)
    (hD : DefinablePolynomialFamily C D)
    (hdegN : ∀ v, (N v).natDegree ≤ M) (hdegD : ∀ v, (D v).natDegree ≤ q) (k : ℕ) :
    Nonempty (FiniteAnalyticGraphs (rationalCriticalRootSet C N D k)) :=
  finiteAnalyticGraphs_of_refinement hRefine
    (rationalCriticalRootSet_definable hC hN hD hdegN hdegD k)
    (rationalCriticalRootSet_finite_fibers C N D k)

/-- Every real regular critical root is represented by one of finitely
many analytic definable branches fixed before all lower-jet cutoffs.
Source: 09-subdivision.tex:403–419,433–465. -/
theorem rationalCriticalRootGraphs {n M q : ℕ} {C : Set (Space n)}
    {N D : Space n → Polynomial ℝ} (hC : GloballySubanalytic C)
    (hN : DefinablePolynomialFamily C N) (hD : DefinablePolynomialFamily C D)
    (hdegN : ∀ v, (N v).natDegree ≤ M) (hdegD : ∀ v, (D v).natDegree ≤ q) (k : ℕ) :
    Nonempty (FiniteAnalyticGraphs (rationalCriticalRootSet C N D k)) :=
  rationalCriticalRootGraphs_of_refinement Hilbert16.Blueprint.Packages.analytic_cell_refinement
    hC hN hD hdegN hdegD k

#print axioms rationalCriticalRootSet_mem_iff
#print axioms rationalCriticalRootSet_definable
#print axioms rationalCriticalRootSet_finite_fibers
#print axioms rationalCriticalRootGraphs_of_refinement
#print axioms rationalCriticalRootGraphs

end Hilbert16.ScalarSubdivision
