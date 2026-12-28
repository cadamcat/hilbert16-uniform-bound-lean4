import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.OfFn
import Hilbert16.MixedLayers.Pending.PiTsumProd
/-!
# Geometric sums over words
-/

noncomputable section

namespace Hilbert16.MixedLayers

open scoped ENNReal

private theorem map_prod_ofFn {α : Type*} [Fintype α] (w : α → ℝ≥0∞)
    {n : ℕ} (f : Fin n → α) :
    (List.map w (List.ofFn f)).prod = ∏ i, w (f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ, List.map_cons, List.prod_cons, Fin.univ_succ]
      simp only [Finset.prod_cons, Finset.prod_map]
      congr 1
      exact ih (fun i => f i.succ)

/- Proof sketch. Encode each list as its length and a finite tuple using
`List.equivSigmaTuple`, then split the sum with `ENNReal.tsum_sigma'`. At each length,
use the finite power expansion to obtain `(∑ x, w x) ^ n`; finish with
`ENNReal.tsum_geometric`. -/
/-- Words over a finite alphabet, weighted by the product of their letter
weights, sum to the geometric series of the total letter weight. -/
theorem ennreal_tsum_list_prod {α : Type*} [Fintype α] (w : α → ℝ≥0∞) :
    ∑' L : List α, (L.map w).prod = (1 - ∑ x, w x)⁻¹ := by
  classical
  have hsum (n : ℕ) :
      ∑' f : Fin n → α, (List.map w (List.ofFn f)).prod = (∑ x, w x) ^ n := by
    rw [tsum_fintype]
    calc
      ∑ f : Fin n → α, (List.map w (List.ofFn f)).prod =
          ∑ f : Fin n → α, ∏ i, w (f i) := by
        apply Finset.sum_congr rfl
        intro f hf
        exact map_prod_ofFn w f
      _ = (∑ x, w x) ^ n := (Fintype.sum_pow w n).symm
  calc
    ∑' L : List α, (L.map w).prod =
        ∑' p : Σ n, Fin n → α, (List.map w (List.ofFn p.2)).prod := by
      simpa [List.equivSigmaTuple] using
        (List.equivSigmaTuple).tsum_eq (fun p : Σ n, Fin n → α =>
          (List.map w (List.ofFn p.2)).prod)
    _ = ∑' n : ℕ, ∑' f : Fin n → α, (List.map w (List.ofFn f)).prod :=
      ENNReal.tsum_sigma' _
    _ = ∑' n : ℕ, (∑ x, w x) ^ n := tsum_congr hsum
    _ = (1 - ∑ x, w x)⁻¹ := ENNReal.tsum_geometric _

end Hilbert16.MixedLayers
