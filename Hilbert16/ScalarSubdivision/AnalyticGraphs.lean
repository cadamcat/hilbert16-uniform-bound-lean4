import Mathlib.Order.Interval.Set.Infinite
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Interfaces.AnalyticCellRefinement
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.Statements
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-! # Finite analytic graphs in definable relations -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

theorem analyticCell_nonempty {n : ℕ} {C : Set (Space n)} (hC : IsAnalyticCell C) :
    C.Nonempty := by
  induction hC with
  | point => exact ⟨fun i => Fin.elim0 i, mem_univ _⟩
  | graph hB f hf ha ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨Fin.snoc p (f p), by simpa using hp⟩
  | band hB f g hf hg haf hag hlt ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨Fin.snoc p ((f p + g p) / 2), ?_⟩
    simp only [mem_setOf_eq, Fin.init_snoc, Fin.snoc_last]
    exact ⟨hp, by linarith [hlt p hp], by linarith [hlt p hp]⟩
  | upperRegion hB f hf ha ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨Fin.snoc p (f p + 1), by simpa using hp⟩
  | lowerRegion hB f hf ha ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨Fin.snoc p (f p - 1), by simpa using hp⟩
  | cylinder hB ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨Fin.snoc p 0, by simpa using hp⟩

structure AnalyticCellGraph {n : ℕ} (C : Set (Space (n + 1))) where
  base : Set (Space n)
  baseCell : IsAnalyticCell base
  function : Space n → ℝ
  definable : GloballySubanalyticOn base function
  analytic : AnalyticOn ℝ function base
  identity : C = {x : Space (n + 1) |
    Fin.init x ∈ base ∧ x (Fin.last n) = function (Fin.init x)}

theorem analyticCell_graph_of_finite_fibers {n : ℕ} {C : Set (Space (n + 1))}
    (hC : IsAnalyticCell C) (hfinite : ∀ p, {t : ℝ | Fin.snoc p t ∈ C}.Finite) :
    Nonempty (AnalyticCellGraph C) := by
  cases hC with
  | graph hB f hf ha => exact ⟨⟨_, hB, f, hf, ha, rfl⟩⟩
  | band hB f g hf hg haf hag hlt =>
    obtain ⟨p, hp⟩ := analyticCell_nonempty hB
    exfalso
    apply Ioo_infinite (hlt p hp)
    apply (hfinite p).subset
    intro t ht
    simpa only [mem_setOf_eq, Fin.init_snoc, Fin.snoc_last, mem_Ioo] using And.intro hp ht
  | upperRegion hB f hf ha =>
    obtain ⟨p, hp⟩ := analyticCell_nonempty hB
    exfalso
    apply Ioi_infinite (f p)
    apply (hfinite p).subset
    intro t ht
    simpa only [mem_setOf_eq, Fin.init_snoc, Fin.snoc_last, mem_Ioi] using And.intro hp ht
  | lowerRegion hB f hf ha =>
    obtain ⟨p, hp⟩ := analyticCell_nonempty hB
    exfalso
    apply Iio_infinite (f p)
    apply (hfinite p).subset
    intro t ht
    simpa only [mem_setOf_eq, Fin.init_snoc, Fin.snoc_last, mem_Iio] using And.intro hp ht
  | cylinder hB =>
    obtain ⟨p, hp⟩ := analyticCell_nonempty hB
    exfalso
    apply infinite_univ (α := ℝ)
    apply (hfinite p).subset
    intro t ht
    simpa only [mem_setOf_eq, Fin.init_snoc] using hp

/-- A finite graph decomposition with analytic definable branches over
analytic base cells. Source: 09-subdivision.tex:50–67,158–164. -/
structure FiniteAnalyticGraphs {n : ℕ} (X : Set (Space (n + 1))) where
  count : ℕ
  base : Fin count → Set (Space n)
  baseCell : ∀ i, IsAnalyticCell (base i)
  function : Fin count → Space n → ℝ
  definable : ∀ i, GloballySubanalyticOn (base i) (function i)
  analytic : ∀ i, AnalyticOn ℝ (function i) (base i)
  covers : ∀ p t, Fin.snoc p t ∈ X ↔ ∃ i, p ∈ base i ∧ t = function i p

theorem finiteAnalyticGraphs_of_refinement (hRefine : AnalyticCellRefinement)
    {n : ℕ} {X : Set (Space (n + 1))} (hX : GloballySubanalytic X)
    (hfinite : ∀ p, {t : ℝ | Fin.snoc p t ∈ X}.Finite) :
    Nonempty (FiniteAnalyticGraphs X) := by
  classical
  obtain ⟨D, hcompat, _⟩ := hRefine (n + 1) 1 0 (fun _ => X)
    (fun j => Fin.elim0 j) (fun _ => hX) (fun j => Fin.elim0 j)
  let I := {i : Fin D.count // D.cell i ⊆ X}
  let e := Fintype.equivFin I
  let G : (i : I) → AnalyticCellGraph (D.cell i.val) := fun i =>
    Classical.choice (analyticCell_graph_of_finite_fibers (D.analyticCell i.val)
      (fun p => (hfinite p).subset (fun _ ht => i.property ht)))
  refine ⟨{
    count := Fintype.card I
    base := fun j => (G (e.symm j)).base
    baseCell := fun j => (G (e.symm j)).baseCell
    function := fun j => (G (e.symm j)).function
    definable := fun j => (G (e.symm j)).definable
    analytic := fun j => (G (e.symm j)).analytic
    covers := ?_ }⟩
  intro p t
  constructor
  · intro hpt
    obtain ⟨i, hi⟩ := (D.cover (Fin.snoc p t)).mp (mem_univ _)
    have hisub : D.cell i ⊆ X := by
      rcases hcompat i 0 with h | h
      · exact h
      · exact False.elim (disjoint_left.mp h hi hpt)
    let k : I := ⟨i, hisub⟩
    have hg : p ∈ (G k).base ∧ t = (G k).function p := by
      have hmem : Fin.snoc p t ∈ D.cell k.val := hi
      rw [(G k).identity] at hmem
      simpa only [mem_setOf_eq, Fin.init_snoc, Fin.snoc_last] using hmem
    refine ⟨e k, ?_⟩
    change p ∈ (G (e.symm (e k))).base ∧ t = (G (e.symm (e k))).function p
    rw [e.symm_apply_apply]
    exact hg
  · rintro ⟨j, hp, ht⟩
    apply (e.symm j).property
    rw [(G (e.symm j)).identity]
    simpa only [mem_setOf_eq, Fin.init_snoc, Fin.snoc_last] using And.intro hp ht

theorem finiteAnalyticGraphs {n : ℕ} {X : Set (Space (n + 1))}
    (hX : GloballySubanalytic X) (hfinite : ∀ p, {t : ℝ | Fin.snoc p t ∈ X}.Finite) :
    Nonempty (FiniteAnalyticGraphs X) :=
  finiteAnalyticGraphs_of_refinement Hilbert16.Blueprint.Packages.analytic_cell_refinement hX hfinite

#print axioms analyticCell_graph_of_finite_fibers
#print axioms finiteAnalyticGraphs_of_refinement
#print axioms finiteAnalyticGraphs

end Hilbert16.ScalarSubdivision
