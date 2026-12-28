import Hilbert16.Blueprint.Interfaces.AnalyticCellRefinement
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableRational
/-! # Regular coefficient strata before forming any ratios -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

/-- A finite regular cover retains the actual base and all coefficient
zero patterns. Source: 09-subdivision.tex:158–174. -/
structure RegularCoefficientStrata {n r : ℕ} (B : Set (Space n))
    (f : Fin r → Space n → ℝ) where
  count : ℕ
  base : Fin count → Set (Space n)
  baseCell : ∀ j, IsAnalyticCell (base j)
  baseDefinable : ∀ j, GloballySubanalytic (base j)
  subset : ∀ j, base j ⊆ B
  covers : ∀ x, x ∈ B ↔ ∃ j, x ∈ base j
  coefficient_analytic : ∀ j i, AnalyticOn ℝ (f i) (base j)
  coefficient_sign : ∀ j i, HasConstantSign (f i) (base j)

theorem regularCoefficientStrata_of_refinement (hRefine : AnalyticCellRefinement)
    {n r : ℕ} {B : Set (Space n)} (hB : GloballySubanalytic B)
    (f : Fin r → Space n → ℝ) (hf : ∀ i, GloballySubanalyticOn B (f i)) :
    Nonempty (RegularCoefficientStrata B f) := by
  classical
  obtain ⟨D, hcompat, hfunctions⟩ := hRefine n 1 r (fun _ => B)
    (fun i => B.indicator (f i)) (fun _ => hB)
    (fun i => globallySubanalyticOn_indicator (hf i))
  let I := {c : Fin D.count // D.cell c ⊆ B}
  let e := Fintype.equivFin I
  let c (j : Fin (Fintype.card I)) := (e.symm j).val
  have hsub (j : Fin (Fintype.card I)) : D.cell (c j) ⊆ B := (e.symm j).property
  refine ⟨{
    count := Fintype.card I
    base := fun j => D.cell (c j)
    baseCell := fun j => D.analyticCell (c j)
    baseDefinable := fun j => D.definableCell (c j)
    subset := hsub
    covers := ?_
    coefficient_analytic := ?_
    coefficient_sign := ?_ }⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := (D.cover x).mp (mem_univ x)
      have hkb : D.cell k ⊆ B := by
        rcases hcompat k 0 with h | h
        · exact h
        · exact False.elim (disjoint_left.mp h hk hx)
      refine ⟨e ⟨k, hkb⟩, ?_⟩
      simpa only [c, e.symm_apply_apply] using hk
    · rintro ⟨j, hj⟩
      exact hsub j hj
  · intro j i
    apply (hfunctions (c j) i).1.congr
    intro x hx
    exact (Set.indicator_of_mem (hsub j hx) (f i)).symm
  · intro j i
    rcases (hfunctions (c j) i).2 with h | h | h
    · exact Or.inl (fun x hx => by simpa only [Set.indicator_of_mem (hsub j hx)] using h x hx)
    · exact Or.inr (Or.inl (fun x hx => by
        simpa only [Set.indicator_of_mem (hsub j hx)] using h x hx))
    · exact Or.inr (Or.inr (fun x hx => by
        simpa only [Set.indicator_of_mem (hsub j hx)] using h x hx))

theorem regularCoefficientStrata {n r : ℕ} {B : Set (Space n)}
    (hB : GloballySubanalytic B) (f : Fin r → Space n → ℝ)
    (hf : ∀ i, GloballySubanalyticOn B (f i)) :
    Nonempty (RegularCoefficientStrata B f) :=
  regularCoefficientStrata_of_refinement Hilbert16.Blueprint.Packages.analytic_cell_refinement hB f hf

theorem RegularCoefficientStrata.zero_or_nonzero {n r : ℕ} {B : Set (Space n)}
    {f : Fin r → Space n → ℝ} (S : RegularCoefficientStrata B f)
    (j : Fin S.count) (i : Fin r) :
    (∀ x ∈ S.base j, f i x = 0) ∨ (∀ x ∈ S.base j, f i x ≠ 0) := by
  rcases S.coefficient_sign j i with h | h | h
  · exact Or.inr (fun x hx => ne_of_lt (h x hx))
  · exact Or.inl h
  · exact Or.inr (fun x hx => ne_of_gt (h x hx))

#print axioms regularCoefficientStrata_of_refinement
#print axioms regularCoefficientStrata
#print axioms RegularCoefficientStrata.zero_or_nonzero

end Hilbert16.ScalarSubdivision
