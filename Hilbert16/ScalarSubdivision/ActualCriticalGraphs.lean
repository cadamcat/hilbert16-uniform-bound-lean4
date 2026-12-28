import Hilbert16.Blueprint.Interfaces.AnalyticCellRefinement
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticGraphs
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.RegularRootFiniteness
import Hilbert16.ScalarSubdivision.ScalarCoordinateDomains
import Hilbert16.ScalarSubdivision.ScalarJetBounds
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.ScalarStateJets
import Hilbert16.ScalarSubdivision.UniformBoxRealJets
/-! # Finite regular critical graphs on actual scalar coordinate images -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn AnalyticCellRefinement)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem scalarStateJet_eq_extension (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {y : Space (a + 2)} (hy : y ∈ scalarCoordinateDomain P) (n : ℕ) :
    scalarStateJet P n y = (iteratedDeriv n
      (B.extension (Fin.init (Fin.init y)) ((Fin.init y) (Fin.last a)))
        (y (Fin.last (a + 1)) : ℂ)).re := by
  obtain ⟨x, hx, rfl⟩ := hy
  simpa only [boxRealJet, scalarCoordinateTuple_eq_snoc, Fin.init_snoc, Fin.snoc_last] using
    scalarStateJet_eq_boxRealJet P B hx n

theorem scalarCoordinateDomain_state_bound (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {y : Space (a + 2)} (hy : y ∈ scalarCoordinateDomain P) :
    |y (Fin.last (a + 1))| < B.radius := by
  obtain ⟨x, hx, rfl⟩ := hy
  simpa only [scalarCoordinateTuple_eq_snoc, Fin.snoc_last] using (B.estimates x hx).1

theorem scalarBoxScale_positive_onBase (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {q : Space (a + 1)} (hq : q ∈ scalarClockDomain P) :
    0 < scalarBoxScale P B (Fin.init q) (q (Fin.last a)) := by
  obtain ⟨t, x, hx, hxy⟩ := hq
  have hparam := congrArg (fun y : Space (a + 2) => Fin.init (Fin.init y)) hxy
  have hclock := congrArg (fun y : Space (a + 2) => (Fin.init y) (Fin.last a)) hxy
  simp only [scalarCoordinateTuple_eq_snoc, Fin.init_snoc, Fin.snoc_last] at hparam hclock
  simpa only [hparam, hclock] using scalarBoxScale_positive P B hx

theorem scalarBoxScale_onDomain_definable (P : ScalarIdentityPiece A) (B : UniformBoxForm P) :
    GloballySubanalyticOn (scalarCoordinateDomain P)
      (fun y => scalarBoxScale P B (Fin.init (Fin.init y)) ((Fin.init y) (Fin.last a))) := by
  have h := globallySubanalyticOn_polynomial_preimage (scalarBoxScale_definable P B)
    (fun i => MvPolynomial.X i.castSucc)
  simp only [MvPolynomial.eval_X] at h
  apply globallySubanalyticOn_mono h (scalarCoordinateDomain_definable P)
  intro y hy
  change ∃ t : ℝ, Fin.snoc (Fin.init y) t ∈ scalarCoordinateDomain P
  exact ⟨y (Fin.last (a + 1)), by simpa only [Fin.snoc_init_self] using hy⟩

def regularScalarCriticalSet (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    (n : ℕ) (θ : ℝ) : Set (Space (a + 2)) :=
  {y | y ∈ scalarCoordinateDomain P ∧ scalarStateJet P n y = 0 ∧
    θ * scalarBoxScale P B (Fin.init (Fin.init y)) ((Fin.init y) (Fin.last a)) ≤
      |scalarStateJet P (n + 1) y|}

/-- All actual regular candidates are selected before imposing any
lower-jet cutoff. Source: 09-subdivision.tex:433–465. -/
theorem regularScalarCriticalSet_definable (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    (n : ℕ) (θ : ℝ) : GloballySubanalytic (regularScalarCriticalSet P B n θ) := by
  have hzero := globallySubanalytic_definable_preimage (scalarCoordinateDomain_definable P)
    (fun _ : Fin 1 => scalarStateJet P n) (fun _ => scalarStateJet_definable P B n)
    (globallySubanalytic_polynomial_eq (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ))
  simp only [mem_setOf_eq, MvPolynomial.eval_X] at hzero
  have hmargin := globallySubanalyticOn_polynomial_operation (scalarCoordinateDomain_definable P)
    (fun _ : Fin 1 => fun y => scalarBoxScale P B (Fin.init (Fin.init y))
      ((Fin.init y) (Fin.last a))) (fun _ => scalarBoxScale_onDomain_definable P B)
    (MvPolynomial.C θ * MvPolynomial.X 0)
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hmargin
  have hbad := globallySubanalytic_lt
    (globallySubanalyticOn_abs (scalarStateJet_definable P B (n + 1))) hmargin
  convert hzero.inter hbad.compl using 1
  ext y
  simp only [regularScalarCriticalSet, mem_setOf_eq, mem_inter_iff, mem_compl_iff, not_and, not_lt]
  tauto

theorem regularScalarCriticalSet_finite_fibers (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    (n : ℕ) {θ : ℝ} (hθ : 0 < θ) (q : Space (a + 1)) :
    {t : ℝ | Fin.snoc q t ∈ regularScalarCriticalSet P B n θ}.Finite := by
  by_cases hq : q ∈ scalarClockDomain P
  · let K : Set ℝ := Icc (-(3 * B.radius / 2)) (3 * B.radius / 2)
    have hroom (t : ℝ) (ht : t ∈ K) : |t| < 2 * B.radius :=
      (abs_le.mpr ht).trans_lt (by linarith [B.radius_positive])
    have hfinite := finite_regular_roots_on_compact
      (f := boxRealJet B n (Fin.init q) (q (Fin.last a)))
      (g := boxRealJet B (n + 1) (Fin.init q) (q (Fin.last a)))
      (K := K) isCompact_Icc
      (fun t ht => (boxRealJet_hasDerivAt B _ _ n (hroom t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (boxRealJet_hasDerivAt B _ _ (n + 1) (hroom t ht)).continuousAt.continuousWithinAt)
      (fun t ht => boxRealJet_hasDerivAt B _ _ n (hroom t ht))
      (mul_pos hθ (scalarBoxScale_positive_onBase P B hq))
    apply hfinite.subset
    intro t ht
    have hmem := ht.1
    have hstate := scalarCoordinateDomain_state_bound P B hmem
    simp only [Fin.snoc_last] at hstate
    have hjet (j : ℕ) : scalarStateJet P j (Fin.snoc q t) =
        boxRealJet B j (Fin.init q) (q (Fin.last a)) t := by
      simpa only [Fin.init_snoc, Fin.snoc_last, boxRealJet] using
        scalarStateJet_eq_extension P B hmem j
    refine ⟨abs_le.mp (hstate.le.trans (by linarith [B.radius_positive])), ?_, ?_⟩
    · rw [← hjet]
      exact ht.2.1
    · simpa only [Fin.init_snoc, Fin.snoc_last, hjet] using ht.2.2
  · have hempty : {t : ℝ | Fin.snoc q t ∈ regularScalarCriticalSet P B n θ} = ∅ := by
      ext t
      constructor
      · intro ht
        exact (hq ⟨t, ht.1⟩).elim
      · intro ht
        exact ht.elim
    rw [hempty]
    exact finite_empty

theorem regularScalarCriticalGraphs_of_refinement (hRefine : AnalyticCellRefinement)
    (P : ScalarIdentityPiece A) (B : UniformBoxForm P) (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    Nonempty (FiniteAnalyticGraphs (regularScalarCriticalSet P B n θ)) :=
  finiteAnalyticGraphs_of_refinement hRefine (regularScalarCriticalSet_definable P B n θ)
    (regularScalarCriticalSet_finite_fibers P B n hθ)

theorem regularScalarCriticalGraphs (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    Nonempty (FiniteAnalyticGraphs (regularScalarCriticalSet P B n θ)) :=
  regularScalarCriticalGraphs_of_refinement Packages.analytic_cell_refinement P B n hθ

#print axioms scalarStateJet_eq_extension
#print axioms scalarBoxScale_onDomain_definable
#print axioms regularScalarCriticalSet_definable
#print axioms regularScalarCriticalSet_finite_fibers
#print axioms regularScalarCriticalGraphs_of_refinement
#print axioms regularScalarCriticalGraphs

end Hilbert16.ScalarSubdivision
