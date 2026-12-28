import Hilbert16.Preparation.CellBases
import Hilbert16.Preparation.RootCells
import Hilbert16.Preparation.Statements
/-!
# Analytic functions carried by graph cells

An analytic cylindrical cell contained in the graph of a scalar
function makes that function analytic on its parameter base.
Every non-graph constructor has at least two points in each scalar
fiber, so it cannot be contained in a single-valued graph.
-/

namespace Hilbert16.Preparation

open Set

/-- A function is analytic on the base of any analytic cell contained in its graph. -/
theorem IsAnalyticCell.analyticOn_of_graph
    {n : ℕ} {C : Set (Space (n + 1))} (hC : IsAnalyticCell C)
    (f : Space n → ℝ)
    (hgraph : ∀ z ∈ C, z (Fin.last n) = f (Fin.init z)) :
    AnalyticOn ℝ f (Hilbert16.Preparation.parameterBase C) := by
  have hsingle (p : Space n) (u v : ℝ)
      (hu : Fin.snoc p u ∈ C) (hv : Fin.snoc p v ∈ C) : u = v := by
    have hu' : u = f p := by
      simpa only [Fin.init_snoc, Fin.snoc_last] using hgraph _ hu
    have hv' : v = f p := by
      simpa only [Fin.init_snoc, Fin.snoc_last] using hgraph _ hv
    exact hu'.trans hv'.symm
  cases hC with
  | graph hB g _hg ha =>
      rename_i B
      have hbase : Hilbert16.Preparation.parameterBase {z : Space (n + 1) |
          Fin.init z ∈ B ∧ z (Fin.last n) = g (Fin.init z)} = B := by
        ext p
        simp [Hilbert16.Preparation.parameterBase]
      rw [hbase]
      apply ha.congr
      intro p hp
      have hm : (Fin.snoc p (g p) : Space (n + 1)) ∈
          {z : Space (n + 1) | Fin.init z ∈ B ∧ z (Fin.last n) = g (Fin.init z)} := by
        simpa only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using
          And.intro hp (rfl : g p = g p)
      simpa only [Fin.init_snoc, Fin.snoc_last] using (hgraph _ hm).symm
  | band hB g q _hg _hq _ha _hq_a hlt =>
      obtain ⟨p, hp⟩ := hB.nonempty
      have hpq := hlt p hp
      have heq := hsingle p ((3 * g p + q p) / 4) ((g p + 3 * q p) / 4)
        (by
          simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
          exact ⟨hp, by linarith, by linarith⟩)
        (by
          simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
          exact ⟨hp, by linarith, by linarith⟩)
      exfalso
      linarith
  | upperRegion hB g _hg _ha =>
      obtain ⟨p, hp⟩ := hB.nonempty
      have heq := hsingle p (g p + 1) (g p + 2)
        (by
          simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
          exact ⟨hp, by linarith⟩)
        (by
          simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
          exact ⟨hp, by linarith⟩)
      exfalso
      linarith
  | lowerRegion hB g _hg _ha =>
      obtain ⟨p, hp⟩ := hB.nonempty
      have heq := hsingle p (g p - 1) (g p - 2)
        (by
          simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
          exact ⟨hp, by linarith⟩)
        (by
          simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
          exact ⟨hp, by linarith⟩)
      exfalso
      linarith
  | cylinder hB =>
      obtain ⟨p, hp⟩ := hB.nonempty
      have heq : (0 : ℝ) = 1 := hsingle p 0 1
        (by simpa only [mem_ofPred_eq, Fin.init_snoc] using hp)
        (by simpa only [mem_ofPred_eq, Fin.init_snoc] using hp)
      exact (zero_ne_one heq).elim

end Hilbert16.Preparation
