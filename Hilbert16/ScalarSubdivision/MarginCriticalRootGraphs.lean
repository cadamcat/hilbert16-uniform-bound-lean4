import Hilbert16.Blueprint.Interfaces.AnalyticCellRefinement
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticGraphs
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinablePolynomialCalculus
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.RationalCriticalRootGraphs
import Hilbert16.ScalarSubdivision.RealRationalJetNumerators
import Hilbert16.ScalarSubdivision.RealRationalJetRegularity
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Full critical root graphs with prescribed room and derivative margins -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

def marginCriticalRootSet {n : ℕ} (C : Set (Space n))
    (N D : Space n → Polynomial ℝ) (s m : Space n → ℝ) (k : ℕ) (r : ℝ) :
    Set (Space (n + 1)) :=
  {y | y ∈ rationalCriticalRootSet C N D k ∧ |y (Fin.last n)| < r ∧
    m (Fin.init y) ≤ |s (Fin.init y) * iteratedDeriv (k + 1)
      (fun t : ℝ => (N (Fin.init y)).eval t / (D (Fin.init y)).eval t) (y (Fin.last n))|}

theorem marginCriticalRootSet_mem_iff {n : ℕ} (C : Set (Space n))
    (N D : Space n → Polynomial ℝ) (s m : Space n → ℝ) (k : ℕ) (r : ℝ)
    (v : Space n) (t : ℝ) :
    Fin.snoc v t ∈ marginCriticalRootSet C N D s m k r ↔
      Fin.snoc v t ∈ rationalCriticalRootSet C N D k ∧ |t| < r ∧
        m v ≤ |s v * iteratedDeriv (k + 1) (fun z : ℝ => (N v).eval z / (D v).eval z) t| := by
  simp only [marginCriticalRootSet, mem_setOf_eq, Fin.init_snoc, Fin.snoc_last]

/-- The margin is imposed on the whole coefficient base before any
lower-jet or displacement restriction. It can use a definable box scale.
Source: 09-subdivision.tex:433–465. -/
theorem marginCriticalRootSet_definable {n M q : ℕ} {C : Set (Space n)}
    {N D : Space n → Polynomial ℝ} {s m : Space n → ℝ}
    (hC : GloballySubanalytic C) (hN : DefinablePolynomialFamily C N)
    (hD : DefinablePolynomialFamily C D) (hs : GloballySubanalyticOn C s)
    (hm : GloballySubanalyticOn C m)
    (hdegN : ∀ v, (N v).natDegree ≤ M) (hdegD : ∀ v, (D v).natDegree ≤ q)
    (k : ℕ) (r : ℝ) : GloballySubanalytic (marginCriticalRootSet C N D s m k r) := by
  let X := rationalCriticalRootSet C N D k
  have hX : GloballySubanalytic X := rationalCriticalRootSet_definable hC hN hD hdegN hdegD k
  have hx (j : Fin n) : GloballySubanalyticOn X (fun y => Fin.init y j) := by
    simpa only [MvPolynomial.eval_X, Fin.init] using
      globallySubanalytic_polynomialGraphOn hX (MvPolynomial.X j.castSucc)
  have hpull {f : Space n → ℝ} (hf : GloballySubanalyticOn C f) :
      GloballySubanalyticOn X (fun y => f (Fin.init y)) := by
    exact globallySubanalyticOn_mono (globallySubanalyticOn_comp_tuple hX
      (fun j y => Fin.init y j) hx hf) hX (fun y hy => ⟨hy, hy.1⟩)
  have hN' : DefinablePolynomialFamily X (fun y => N (Fin.init y)) :=
    hN.comp_tuple hX (fun j y => Fin.init y j) hx (fun _ hy => hy.1)
  have hD' : DefinablePolynomialFamily X (fun y => D (Fin.init y)) :=
    hD.comp_tuple hX (fun j y => Fin.init y j) hx (fun _ hy => hy.1)
  have ht : GloballySubanalyticOn X (fun y => y (Fin.last n)) := by
    simpa only [MvPolynomial.eval_X] using
      globallySubanalytic_polynomialGraphOn hX (MvPolynomial.X (Fin.last n))
  have hjet := real_rational_jet_definable hX hN' hD'
    (fun y => hdegN (Fin.init y)) (fun y => hdegD (Fin.init y)) ht
    (fun _ hy => hy.2.1) (k + 1)
  have hfield := globallySubanalyticOn_abs (globallySubanalyticOn_mul (hpull hs) hjet)
  have hr : GloballySubanalyticOn X (fun _ => r) := by
    simpa using globallySubanalytic_polynomialGraphOn hX (MvPolynomial.C r)
  have hroom := globallySubanalytic_lt (globallySubanalyticOn_abs ht) hr
  have hbad := globallySubanalytic_lt hfield (hpull hm)
  convert hroom.inter hbad.compl using 1
  ext y
  simp only [marginCriticalRootSet, mem_setOf_eq, mem_inter_iff, mem_compl_iff]
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ ¬(_ ∧ _)
  constructor
  · rintro ⟨hy, hroom, hmargin⟩
    exact ⟨⟨hy, hroom⟩, fun h => (not_lt_of_ge hmargin) h.2⟩
  · rintro ⟨⟨hy, hroom⟩, hmargin⟩
    exact ⟨hy, hroom, le_of_not_gt (fun h => hmargin ⟨hy, h⟩)⟩

theorem marginCriticalRootSet_finite_fibers {n : ℕ} (C : Set (Space n))
    (N D : Space n → Polynomial ℝ) (s m : Space n → ℝ) (k : ℕ) (r : ℝ) (v : Space n) :
    {t : ℝ | Fin.snoc v t ∈ marginCriticalRootSet C N D s m k r}.Finite :=
  (rationalCriticalRootSet_finite_fibers C N D k v).subset (fun _ ht => ht.1)

theorem marginCriticalRootGraphs_of_refinement (hRefine : AnalyticCellRefinement)
    {n M q : ℕ} {C : Set (Space n)} {N D : Space n → Polynomial ℝ} {s m : Space n → ℝ}
    (hC : GloballySubanalytic C) (hN : DefinablePolynomialFamily C N)
    (hD : DefinablePolynomialFamily C D) (hs : GloballySubanalyticOn C s)
    (hm : GloballySubanalyticOn C m)
    (hdegN : ∀ v, (N v).natDegree ≤ M) (hdegD : ∀ v, (D v).natDegree ≤ q)
    (k : ℕ) (r : ℝ) : Nonempty (FiniteAnalyticGraphs (marginCriticalRootSet C N D s m k r)) :=
  finiteAnalyticGraphs_of_refinement hRefine
    (marginCriticalRootSet_definable hC hN hD hs hm hdegN hdegD k r)
    (marginCriticalRootSet_finite_fibers C N D s m k r)

/-- Every full room-and-margin candidate is represented before the final
lower thresholds are selected. Source: 09-subdivision.tex:433–465. -/
theorem marginCriticalRootGraphs
    {n M q : ℕ} {C : Set (Space n)} {N D : Space n → Polynomial ℝ} {s m : Space n → ℝ}
    (hC : GloballySubanalytic C) (hN : DefinablePolynomialFamily C N)
    (hD : DefinablePolynomialFamily C D) (hs : GloballySubanalyticOn C s)
    (hm : GloballySubanalyticOn C m)
    (hdegN : ∀ v, (N v).natDegree ≤ M) (hdegD : ∀ v, (D v).natDegree ≤ q)
    (k : ℕ) (r : ℝ) : Nonempty (FiniteAnalyticGraphs (marginCriticalRootSet C N D s m k r)) :=
  marginCriticalRootGraphs_of_refinement Hilbert16.Blueprint.Packages.analytic_cell_refinement
    hC hN hD hs hm hdegN hdegD k r

#print axioms marginCriticalRootSet_mem_iff
#print axioms marginCriticalRootSet_definable
#print axioms marginCriticalRootSet_finite_fibers
#print axioms marginCriticalRootGraphs_of_refinement
#print axioms marginCriticalRootGraphs

end Hilbert16.ScalarSubdivision
