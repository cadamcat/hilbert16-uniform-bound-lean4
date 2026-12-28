import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticGraphs
/-! # Open clock fibers of analytic cells -/

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

/-- A clock fiber of an analytic cell is open unless the cell is a graph.
The graph alternative supplies its actual clock value.
Source: 09-subdivision.tex:50–67,158–164. -/
theorem analyticCell_open_clock_or_graph {n : ℕ} {C : Set (Space (n + 1))}
    (hC : IsAnalyticCell C) :
    (∀ p : Space n, IsOpen {t : ℝ | Fin.snoc p t ∈ C}) ∨
      ∃ c : Space n → ℝ, ∀ p t, Fin.snoc p t ∈ C → t = c p := by
  cases hC with
  | graph hB f hf ha =>
    right
    exact ⟨f, fun p t ht => by simpa only [mem_setOf_eq,
      Fin.init_snoc, Fin.snoc_last] using ht.2⟩
  | @band _ B hB f g hf hg haf hag hlt =>
    left
    intro p
    by_cases hp : p ∈ B
    · simpa only [mem_setOf_eq, Fin.init_snoc, Fin.snoc_last, hp, true_and, Set.Ioo_def] using
        (isOpen_Ioo : IsOpen (Ioo (f p) (g p)))
    · simpa only [mem_setOf_eq, Fin.init_snoc, Fin.snoc_last, hp, false_and,
        setOf_false] using (isOpen_empty : IsOpen (∅ : Set ℝ))
  | @upperRegion _ B hB f hf ha =>
    left
    intro p
    by_cases hp : p ∈ B
    · simpa only [mem_setOf_eq, Fin.init_snoc, Fin.snoc_last, hp, true_and, Set.Ioi_def] using
        (isOpen_Ioi : IsOpen (Ioi (f p)))
    · simpa only [mem_setOf_eq, Fin.init_snoc, Fin.snoc_last, hp, false_and,
        setOf_false] using (isOpen_empty : IsOpen (∅ : Set ℝ))
  | @lowerRegion _ B hB f hf ha =>
    left
    intro p
    by_cases hp : p ∈ B
    · simpa only [mem_setOf_eq, Fin.init_snoc, Fin.snoc_last, hp, true_and, Set.Iio_def] using
        (isOpen_Iio : IsOpen (Iio (f p)))
    · simpa only [mem_setOf_eq, Fin.init_snoc, Fin.snoc_last, hp, false_and,
        setOf_false] using (isOpen_empty : IsOpen (∅ : Set ℝ))
  | @cylinder _ B hB =>
    left
    intro p
    by_cases hp : p ∈ B
    · simpa only [mem_setOf_eq, Fin.init_snoc, hp, setOf_true] using
        (isOpen_univ : IsOpen (univ : Set ℝ))
    · simpa only [mem_setOf_eq, Fin.init_snoc, hp, setOf_false] using
        (isOpen_empty : IsOpen (∅ : Set ℝ))

theorem analyticOn_open_clock_fiber {n : ℕ} {C : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (hf : AnalyticOn ℝ f C) (p : Space n)
    (hopen : IsOpen {t : ℝ | Fin.snoc p t ∈ C}) :
    AnalyticOnNhd ℝ (fun t => f (Fin.snoc p t)) {t : ℝ | Fin.snoc p t ∈ C} := by
  have hsnoc : AnalyticOn ℝ (fun t : ℝ => (Fin.snoc p t : Space (n + 1)))
      {t : ℝ | Fin.snoc p t ∈ C} := by
    apply AnalyticOn.pi
    intro i
    exact Fin.lastCases (by simpa using (analyticOn_id :
      AnalyticOn ℝ (fun t : ℝ => t) {t : ℝ | Fin.snoc p t ∈ C}))
      (fun j => by simpa using (analyticOn_const :
        AnalyticOn ℝ (fun _ : ℝ => p j) {t : ℝ | Fin.snoc p t ∈ C})) i
  have hcomp := hf.comp hsnoc (fun _ ht => ht)
  intro t ht
  exact AnalyticOn.analyticAt (hopen.mem_nhds ht) hcomp

#print axioms analyticCell_open_clock_or_graph
#print axioms analyticOn_open_clock_fiber

end Hilbert16.ScalarSubdivision
