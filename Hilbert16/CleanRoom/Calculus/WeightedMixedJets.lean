import Hilbert16.CleanRoom.Calculus.WeightedCurveJets
import Hilbert16.ImplicitRoots.Frames
/-! # Weighted mixed jets with a specified retained coordinate -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.ImplicitRoots
open scoped BigOperators ContDiff

variable {E W V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype ι] [DecidableEq ι]

/-- A frame word outside the marked set contributes zero when one argument has
no coordinates outside that set. The other words pay their own weights.
Source: `04-calculus.tex:588–605,856–869,943–967`. -/
theorem weightedFrame_apply_le_marked (F : CoordFrame W ι) {j : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => W) V) (w : Fin j → W)
    (weight : ι → ℝ) (marked : Set ι) (e : Fin j) {K : ℝ} (nonnegative : 0 ≤ K)
    (coordinates : ∀ a i, |F.coord i (w a)| ≤ weight i)
    (supported : ∀ i ∉ marked, F.coord i (w e) = 0)
    (derivative : ∀ t : Fin j → ι, (∃ i, t i ∈ marked) →
      (∏ k, weight (t k)) * ‖L (fun k => F.vec (t k))‖ ≤ K) :
    ‖L w‖ ≤ (Fintype.card ι : ℝ) ^ j * K := by
  calc
    ‖L w‖ ≤ ∑ t : Fin j → ι, (∏ k, |F.coord (t k) (w k)|) * ‖L (fun k => F.vec (t k))‖ :=
      F.norm_apply_le L w
    _ ≤ ∑ _t : Fin j → ι, K := by
      apply Finset.sum_le_sum
      intro t _
      by_cases hit : ∃ i, t i ∈ marked
      · exact (mul_le_mul_of_nonneg_right
          (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun k _ => coordinates k (t k)))
          (norm_nonneg _)).trans (derivative t hit)
      · have zero : ∏ k, |F.coord (t k) (w k)| = 0 := Finset.prod_eq_zero (Finset.mem_univ e)
          (by simp only [supported (t e) (fun h => hit ⟨e, h⟩), abs_zero])
        rw [zero, zero_mul]
        exact nonnegative
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

/-- In the finite chain rule, an inner derivative block supported on the marked inputs
forces every nonzero term to read a marked derivative of the ambient function.
Source: `04-calculus.tex:588–605,856–869,943–967`. -/
theorem weightedMixedJet_le_marked (F : CoordFrame W ι)
    {f : E → W} {g : W → V} {x : E} {a : ℕ} (positiveOrder : 0 < a) (word : Fin a → E)
    (inner : ContDiffAt ℝ a f x) (outer : ContDiffAt ℝ a g (f x))
    (weight : ι → ℝ) (marked : Set ι) {K : ℝ} (nonnegative : 0 ≤ K)
    (coordinates : ∀ (c : OrderedFinpartition a) r i,
      |F.coord i (iteratedFDeriv ℝ (c.partSize r) f x (word ∘ c.emb r))| ≤ weight i)
    (supported : ∀ c : OrderedFinpartition a, ∃ e : Fin c.length, ∀ i ∉ marked,
      F.coord i (iteratedFDeriv ℝ (c.partSize e) f x (word ∘ c.emb e)) = 0)
    (derivative : ∀ r, 1 ≤ r → r ≤ a → ∀ t : Fin r → ι, (∃ i, t i ∈ marked) →
      (∏ k, weight (t k)) * ‖iteratedFDeriv ℝ r g (f x) (fun k => F.vec (t k))‖ ≤ K) :
    ‖iteratedFDeriv ℝ a (g ∘ f) x word‖ ≤
      (∑ c : OrderedFinpartition a, (Fintype.card ι : ℝ) ^ c.length) * K := by
  rw [iteratedFDeriv_comp outer inner le_rfl]
  simp only [FormalMultilinearSeries.taylorComp, ContinuousMultilinearMap.sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply, ftaylorSeries]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro c _
  obtain ⟨e, support⟩ := supported c
  exact weightedFrame_apply_le_marked F _ _ weight marked e nonnegative
    (coordinates c) support (derivative c.length (c.length_pos positiveOrder) c.length_le)

#print axioms weightedFrame_apply_le_marked
#print axioms weightedMixedJet_le_marked

end Hilbert16.CleanRoom
