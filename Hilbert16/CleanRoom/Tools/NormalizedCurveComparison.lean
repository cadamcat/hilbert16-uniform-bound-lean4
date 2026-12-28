import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Hilbert16.CleanRoom.Tools.NormalizedCurveJets
/-! # Power-small changes of the nondirectional curve jets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Function
open scoped Topology ContDiff

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The normalized derivatives of two compositions have vanishing
difference when the curves have identical base points, bounded
jets, and a jet difference of higher power than the normalization.
Only bounded derivatives of the outer function are used. -/
theorem normalized_composite_comparison (f : A → ℝ) (g h : ℕ → ℝ → A) (σ : ℕ → ℝ)
    (q p accuracy : ℕ) (large : p < accuracy) (pos : ∀ a, 0 < σ a)
    (decay : Tendsto σ atTop (𝓝 0))
    (base : ∀ a, g a 0 = h a 0)
    (fSmooth : ∀ a, ContDiffAt ℝ q f (g a 0))
    (gSmooth : ∀ a, ContDiffAt ℝ q (g a) 0) (hSmooth : ∀ a, ContDiffAt ℝ q (h a) 0)
    (K : ℝ) (hK : 0 < K)
    (outer : ∀ᶠ a in atTop, ∀ j ≤ q, ‖iteratedFDeriv ℝ j f (g a 0)‖ ≤ K)
    (inner : ∀ᶠ a in atTop, ∀ j, 0 < j → j ≤ q →
      ‖iteratedDeriv j (g a) 0‖ ≤ K ∧ ‖iteratedDeriv j (h a) 0‖ ≤ K ∧
      ‖iteratedDeriv j (g a) 0-iteratedDeriv j (h a) 0‖ ≤ K * σ a ^ accuracy) :
    Tendsto (fun a => (iteratedDeriv q (f ∘ g a) 0 - iteratedDeriv q (f ∘ h a) 0) / σ a ^ p)
      atTop (𝓝 0) := by
  let term (part : OrderedFinpartition q) (a : ℕ) :=
    (iteratedFDeriv ℝ part.length f (g a 0) (fun i => iteratedDeriv (part.partSize i) (g a) 0) -
      iteratedFDeriv ℝ part.length f (g a 0) (fun i => iteratedDeriv (part.partSize i) (h a) 0)) / σ a ^ p
  have each (part : OrderedFinpartition q) : Tendsto (term part) atTop (𝓝 0) := by
    let B := K * part.length * K^(part.length-1) * K
    have lim : Tendsto (fun a => B * σ a ^ (accuracy-p)) atTop (𝓝 0) := by
      simpa only [zero_pow (show accuracy-p ≠ 0 by omega),mul_zero] using (decay.pow (accuracy-p)).const_mul B
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [outer,inner] with a ho hi
    let D := iteratedFDeriv ℝ part.length f (g a 0)
    let x(i : Fin part.length) := iteratedDeriv (part.partSize i) (g a) 0
    let y(i : Fin part.length) := iteratedDeriv (part.partSize i) (h a) 0
    have xBound : ‖x‖ ≤ K := (pi_norm_le_iff_of_nonneg hK.le).mpr fun i =>
      (hi _ (part.partSize_pos i) (part.partSize_le i)).1
    have yBound : ‖y‖ ≤ K := (pi_norm_le_iff_of_nonneg hK.le).mpr fun i =>
      (hi _ (part.partSize_pos i) (part.partSize_le i)).2.1
    have diff : ‖x-y‖ ≤ K*σ a ^ accuracy := (pi_norm_le_iff_of_nonneg (mul_nonneg hK.le (pow_nonneg (pos a).le _))).mpr fun i =>
      (hi _ (part.partSize_pos i) (part.partSize_le i)).2.2
    have bound := D.norm_image_sub_le x y
    simp only [Fintype.card_fin] at bound
    have upper : ‖D x-D y‖ ≤ B * σ a ^ accuracy := by
      refine bound.trans ?_
      unfold B
      rw [mul_assoc (K * (part.length:ℝ) * K^(part.length-1)) K _]
      gcongr
      · exact ho _ part.length_le
      · exact max_le xBound yBound
    change ‖(D x-D y)/σ a ^ p‖ ≤ B*σ a^(accuracy-p)
    rw [norm_div,Real.norm_of_nonneg (pow_nonneg (pos a).le _)]
    apply (div_le_iff₀ (pow_pos (pos a) _)).mpr
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel large.le]
    exact upper
  have total : Tendsto (fun a => ∑ part, term part a) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun part _ => each part)
  refine total.congr fun a => ?_
  have hs : ContDiffAt ℝ q f (h a 0) := by rw [← base]; exact fSmooth a
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition (fSmooth a) (gSmooth a) le_rfl,
    iteratedDeriv_vcomp_eq_sum_orderedFinpartition hs (hSmooth a) le_rfl,
    ← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro part _
  simp [term,base a]

#print axioms normalized_composite_comparison

end Hilbert16.CleanRoom
