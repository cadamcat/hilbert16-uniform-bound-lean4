import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticGraphs
import Hilbert16.ScalarSubdivision.Definability
/-! # Composition along an analytic scalar graph -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

theorem globallySubanalyticOn_snoc_comp {n : ℕ} {B : Set (Space n)}
    (f : Space n → ℝ) (g : Space (n + 1) → ℝ)
    (hg : GloballySubanalyticOn
      {q : Space (n + 1) | Fin.init q ∈ B ∧ q (Fin.last n) = f (Fin.init q)} g) :
    GloballySubanalyticOn B (fun p => g (Fin.snoc p (f p))) := by
  unfold GloballySubanalyticOn at hg ⊢
  let swap : Fin (n + 1 + 1) → MvPolynomial (Fin (n + 1 + 1)) ℝ :=
    Fin.snoc
      (Fin.snoc (fun i => MvPolynomial.X i.castSucc.castSucc)
        (MvPolynomial.X (Fin.last (n + 1))))
      (MvPolynomial.X (Fin.last n).castSucc)
  have heval (q : Space (n + 1 + 1)) :
      (fun i => MvPolynomial.eval q (swap i)) =
        Fin.snoc (Fin.snoc (Fin.init (Fin.init q)) (q (Fin.last (n + 1))))
          (q (Fin.last n).castSucc) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [swap]
    · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [swap, Fin.init]
  have hpre := hg.polynomialPreimage swap
  simp_rw [heval, mem_setOf_eq, Fin.init_snoc, Fin.snoc_last] at hpre
  have hproj := hpre.projection
  simp_rw [mem_setOf_eq, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc] at hproj
  simpa only [and_assoc, exists_and_left, exists_eq_left] using hproj

theorem analyticOn_snoc {n : ℕ} {B : Set (Space n)} {f : Space n → ℝ}
    (hf : AnalyticOn ℝ f B) :
    AnalyticOn ℝ (fun p : Space n => (Fin.snoc p (f p) : Space (n + 1))) B := by
  apply AnalyticOn.pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using hf
  · simp only [Fin.snoc_castSucc]
    intro p hp
    exact ((ContinuousLinearMap.proj (R := ℝ) j).analyticAt p).analyticWithinAt

theorem analyticOn_snoc_comp {n : ℕ} {B : Set (Space n)}
    {f : Space n → ℝ} {g : Space (n + 1) → ℝ}
    (hf : AnalyticOn ℝ f B)
    (hg : AnalyticOn ℝ g
      {q : Space (n + 1) | Fin.init q ∈ B ∧ q (Fin.last n) = f (Fin.init q)}) :
    AnalyticOn ℝ (fun p => g (Fin.snoc p (f p))) B := by
  apply hg.comp (analyticOn_snoc hf)
  intro p hp
  simpa only [mem_setOf_eq, Fin.init_snoc, Fin.snoc_last, and_true] using hp

#print axioms globallySubanalyticOn_snoc_comp
#print axioms analyticOn_snoc_comp

end Hilbert16.ScalarSubdivision
