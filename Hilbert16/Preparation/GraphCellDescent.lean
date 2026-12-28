import Hilbert16.Preparation.GraphCellAnalyticity
import Hilbert16.Preparation.Statements
/-!
# Analyticity and signs on graph-cell bases

Lifting a parameter point to its unique point in a graph cell
transfers analytic functions and constant signs to the parameter base.
-/

namespace Hilbert16.Preparation

open Set

/-- Analyticity of a function pulled back along the initial-coordinate
projection descends through an analytic graph cell. -/
theorem IsAnalyticCell.analyticOn_of_init_of_graph
    {n : ℕ} {C : Set (Space (n + 1))} (hC : IsAnalyticCell C)
    (f : Space n → ℝ)
    (hgraph : ∀ z ∈ C, z (Fin.last n) = f (Fin.init z))
    (g : Space n → ℝ)
    (hg : AnalyticOn ℝ (fun z => g (Fin.init z)) C) :
    AnalyticOn ℝ g (Hilbert16.Preparation.parameterBase C) := by
  let L : Space n → Space (n + 1) := fun p => Fin.snoc p (f p)
  have hf := hC.analyticOn_of_graph f hgraph
  have hL : AnalyticOn ℝ L (Hilbert16.Preparation.parameterBase C) := by
    apply AnalyticOn.pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [L, Fin.snoc_last] using hf
    · simp only [L, Fin.snoc_castSucc]
      exact (ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticOn _
  have hmap : MapsTo L (Hilbert16.Preparation.parameterBase C) C := by
    rintro p ⟨u, hu⟩
    have hu' : u = f p := by
      simpa only [Fin.init_snoc, Fin.snoc_last] using hgraph _ hu
    simpa only [L, hu'] using hu
  have h := hg.comp hL hmap
  simp only [Function.comp_def, L, Fin.init_snoc] at h
  exact h

/-- A constant sign for a function of the initial coordinates descends
to the parameter base of any set. -/
theorem HasConstantSign.of_init
    {n : ℕ} {C : Set (Space (n + 1))} {g : Space n → ℝ}
    (hg : HasConstantSign (fun z => g (Fin.init z)) C) :
    HasConstantSign g (parameterBase C) := by
  rcases hg with hneg | hzero | hpos
  · exact Or.inl (fun p ⟨u, hu⟩ => by
      simpa only [Fin.init_snoc] using hneg (Fin.snoc p u) hu)
  · exact Or.inr (Or.inl (fun p ⟨u, hu⟩ => by
      simpa only [Fin.init_snoc] using hzero (Fin.snoc p u) hu))
  · exact Or.inr (Or.inr (fun p ⟨u, hu⟩ => by
      simpa only [Fin.init_snoc] using hpos (Fin.snoc p u) hu))

end Hilbert16.Preparation
