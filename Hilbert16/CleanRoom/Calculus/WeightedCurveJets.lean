import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.ImplicitRoots.RealJets
/-! # Finite chain rules with coordinate-dependent path weights -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.ImplicitRoots
open scoped ContDiff

variable {W V ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [DecidableEq ι]

/-- An independent derivative on each frame word pays the product
of the weights attached to the same word. Source: `04-calculus.tex:588–605,856–869`. -/
theorem weightedFrame_apply_le (F : CoordFrame W ι) {j : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => W) V) (w : Fin j → W)
    (weight : ι → ℝ) {K : ℝ}
    (coordinates : ∀ a i, |F.coord i (w a)| ≤ weight i)
    (derivative : ∀ t : Fin j → ι,
      (∏ k, weight (t k)) * ‖L (fun k => F.vec (t k))‖ ≤ K) :
    ‖L w‖ ≤ (Fintype.card ι : ℝ) ^ j * K := by
  calc
    ‖L w‖ ≤ ∑ t : Fin j → ι, (∏ k, |F.coord (t k) (w k)|) * ‖L (fun k => F.vec (t k))‖ :=
      F.norm_apply_le L w
    _ ≤ ∑ _t : Fin j → ι, K := by
      apply Finset.sum_le_sum
      intro t _
      exact (mul_le_mul_of_nonneg_right
        (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun k _ => coordinates k (t k)))
        (norm_nonneg _)).trans (derivative t)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

/-- All vertical path factors can be paid by weighted independent jets
of the old representative. The constant counts only the finite
chain-rule terms. Source: `04-calculus.tex:588–605,856–869`. -/
theorem weightedCurveJet_le (F : CoordFrame W ι)
    {f : ℝ → W} {g : W → V} {t : ℝ} {a : ℕ} (positiveOrder : 0 < a)
    (curve : ContDiffAt ℝ a f t) (function : ContDiffAt ℝ a g (f t))
    (weight : ι → ℝ) {K : ℝ}
    (pathJet : ∀ r, 1 ≤ r → r ≤ a → ∀ i,
      |F.coord i (iteratedFDeriv ℝ r f t (fun _ => 1))| ≤ weight i)
    (derivative : ∀ r, 1 ≤ r → r ≤ a → ∀ word : Fin r → ι,
      (∏ k, weight (word k)) *
        ‖iteratedFDeriv ℝ r g (f t) (fun k => F.vec (word k))‖ ≤ K) :
    ‖iteratedFDeriv ℝ a (g ∘ f) t (fun _ => 1)‖ ≤
      (∑ c : OrderedFinpartition a, (Fintype.card ι : ℝ) ^ c.length) * K := by
  rw [iteratedFDeriv_comp function curve le_rfl]
  simp only [FormalMultilinearSeries.taylorComp, ContinuousMultilinearMap.sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply, ftaylorSeries]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro c _
  exact weightedFrame_apply_le F _ (fun j => iteratedFDeriv ℝ (c.partSize j) f t (fun _ => 1))
    weight
    (fun j i => pathJet _ (c.partSize_pos j) (c.partSize_le j) i)
    (derivative c.length (c.length_pos positiveOrder) c.length_le)

open Hilbert16.Blueprint Set

private theorem scalarJet_eq_dirJet {n : ℕ} (word : List (ComplexDerivativeSlot n))
    (f : ComplexSpace n → ℂ) :
    complexIndependentJet word f = dirJet (word.map (complexFrame n).vec) f := by
  induction word with
  | nil => rfl
  | cons a word ih => simp only [complexIndependentJet, List.map_cons, dirJet, ih, complexFrame]

/-- The old representative's independent jets give the weighted bound
for one actual vertical derivative. Source: `04-calculus.tex:588–605,856–869`. -/
theorem weightedComplexCurve_realJet_le {n : ℕ}
    {f : ℝ → ComplexSpace n} {g : ComplexSpace n → ℂ} {t : ℝ} {a : ℕ}
    (positive : 0 < a) (curve : ContDiffAt ℝ a f t)
    {D : Set (ComplexSpace n)} (domain : IsOpen D) (target : f t ∈ D)
    (smooth : ContDiffOn ℝ a g D)
    (weight : ComplexDerivativeSlot n → ℝ) {K : ℝ}
    (pathJet : ∀ r, 1 ≤ r → r ≤ a → ∀ i,
      |(complexFrame n).coord i (iteratedFDeriv ℝ r f t (fun _ => 1))| ≤ weight i)
    (derivative : ∀ r, 1 ≤ r → r ≤ a → ∀ word : Fin r → ComplexDerivativeSlot n,
      (∏ k, weight (word k)) * ‖complexIndependentJet (List.ofFn word) g (f t)‖ ≤ K) :
    ‖realJet a (g ∘ f) t‖ ≤
      (∑ c : OrderedFinpartition a, (Fintype.card (ComplexDerivativeSlot n) : ℝ) ^ c.length) * K := by
  simpa only [realJet, ← iteratedDeriv_eq_iterate, iteratedDeriv_eq_iteratedFDeriv] using
    weightedCurveJet_le (complexFrame n) positive curve (smooth.contDiffAt (domain.mem_nhds target))
      weight pathJet (fun r hr hle word => by
        rw [← dirJet_ofFn domain smooth (complexFrame n).vec word hle target, ← scalarJet_eq_dirJet]
        exact derivative r hr hle word)

#print axioms weightedFrame_apply_le
#print axioms weightedCurveJet_le
#print axioms weightedComplexCurve_realJet_le

end Hilbert16.CleanRoom
