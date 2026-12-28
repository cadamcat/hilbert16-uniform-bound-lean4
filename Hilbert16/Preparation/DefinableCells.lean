import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.Statements
/-!
# Definability of analytic cylindrical cells

The regions above and below a definable graph are projections of definable
sets. These closure properties give definability of every analytic cell.
-/

namespace Hilbert16.Preparation

open Set

/-- The region strictly above a definable graph is definable. -/
theorem GloballySubanalyticOn.upperRegion {n : ℕ}
    {B : Set (Space n)} {f : Space n → ℝ}
    (hf : GloballySubanalyticOn B f) :
    GloballySubanalytic {z : Space (n + 1) |
      Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n)} := by
  have hgraph := GloballySubanalytic.snocCoordinatePreimage hf
    (fun j : Fin n => j.castSucc.castSucc) (Fin.last (n + 1))
  have hlt : GloballySubanalytic {w : Space (n + 1 + 1) |
      w (Fin.last (n + 1)) < w (Fin.last n).castSucc} := by
    simpa only [MvPolynomial.eval_X] using
      GloballySubanalytic.polynomial_lt (MvPolynomial.X (Fin.last (n + 1)))
        (MvPolynomial.X (Fin.last n).castSucc)
  convert (hgraph.inter hlt).projection using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, Fin.init_snoc, Fin.snoc_last,
    Fin.snoc_castSucc, Function.comp_def]
  constructor
  · rintro ⟨hz, ht⟩
    exact ⟨f (Fin.init z), ⟨hz, rfl⟩, ht⟩
  · rintro ⟨a, ⟨hz, ha⟩, ht⟩
    exact ⟨hz, ha ▸ ht⟩

/-- The region strictly below a definable graph is definable. -/
theorem GloballySubanalyticOn.lowerRegion {n : ℕ}
    {B : Set (Space n)} {f : Space n → ℝ}
    (hf : GloballySubanalyticOn B f) :
    GloballySubanalytic {z : Space (n + 1) |
      Fin.init z ∈ B ∧ z (Fin.last n) < f (Fin.init z)} := by
  have hgraph := GloballySubanalytic.snocCoordinatePreimage hf
    (fun j : Fin n => j.castSucc.castSucc) (Fin.last (n + 1))
  have hlt : GloballySubanalytic {w : Space (n + 1 + 1) |
      w (Fin.last n).castSucc < w (Fin.last (n + 1))} := by
    simpa only [MvPolynomial.eval_X] using
      GloballySubanalytic.polynomial_lt (MvPolynomial.X (Fin.last n).castSucc)
        (MvPolynomial.X (Fin.last (n + 1)))
  convert (hgraph.inter hlt).projection using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, Fin.init_snoc, Fin.snoc_last,
    Fin.snoc_castSucc, Function.comp_def]
  constructor
  · rintro ⟨hz, ht⟩
    exact ⟨f (Fin.init z), ⟨hz, rfl⟩, ht⟩
  · rintro ⟨a, ⟨hz, ha⟩, ht⟩
    exact ⟨hz, ha ▸ ht⟩

/-- Every analytic cylindrical cell is definable in the restricted analytic structure. -/
theorem IsAnalyticCell.globallySubanalytic {n : ℕ} {C : Set (Space n)}
    (hC : IsAnalyticCell C) : GloballySubanalytic C := by
  induction hC with
  | point => exact GloballySubanalytic.univ
  | graph hB f hf ha ih => exact hf
  | band hB f g hf hg haf hag hlt ih =>
      convert hf.upperRegion.inter hg.lowerRegion using 1
      ext z
      simp only [mem_ofPred_eq, mem_inter_iff]
      constructor
      · rintro ⟨hz, hlo, hhi⟩
        exact ⟨⟨hz, hlo⟩, hz, hhi⟩
      · rintro ⟨⟨hz, hlo⟩, _, hhi⟩
        exact ⟨hz, hlo, hhi⟩
  | upperRegion hB f hf ha ih => exact hf.upperRegion
  | lowerRegion hB f hf ha ih => exact hf.lowerRegion
  | cylinder hB ih => exact ih.coordinatePreimage Fin.castSucc

end Hilbert16.Preparation
