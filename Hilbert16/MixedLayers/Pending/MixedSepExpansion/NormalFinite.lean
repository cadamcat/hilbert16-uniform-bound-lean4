import Hilbert16.MixedLayers.Pending.MixedSepExpansion.NormalConstructors
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.NormalFamily
/-! # Finite additions to normally convergent families -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Metric

theorem NormallySummableOn.add {E ι : Type*} [NormedAddCommGroup E]
    {f g : ι → E → ℂ} {U : Set E} (hf : NormallySummableOn f U)
    (hg : NormallySummableOn g U) : NormallySummableOn (fun i x => f i x + g i x) U := by
  intro x hx
  obtain ⟨r, hr, hsub, u, hu, hb⟩ := hf x hx
  obtain ⟨s, hs, _, v, hv, hc⟩ := hg x hx
  refine ⟨min r s, lt_min hr hs, (ball_subset_ball (min_le_left _ _)).trans hsub,
    fun i => u i + v i, hu.add hv, ?_⟩
  intro i y hy
  exact (norm_add_le _ _).trans (add_le_add
    (hb i y ((ball_subset_ball (min_le_left _ _)) hy))
    (hc i y ((ball_subset_ball (min_le_right _ _)) hy)))

theorem NormallySummableOn.congr {E ι : Type*} [NormedAddCommGroup E]
    {f g : ι → E → ℂ} {U : Set E} (hf : NormallySummableOn f U)
    (heq : ∀ i x, f i x = g i x) : NormallySummableOn g U := by
  have hfg : f = g := funext (fun i => funext (heq i))
  rw [← hfg]
  exact hf

theorem normallySummableOn_finite_support {E ι : Type*} [NormedAddCommGroup E]
    {f : ι → E → ℂ} {U : Set E} (hU : IsOpen U) (s : Finset ι)
    (hf : ∀ i, ContinuousOn (f i) U) (hz : ∀ i ∉ s, ∀ x, f i x = 0) :
    NormallySummableOn f U := by
  classical
  let u : ι → ℝ := fun i => if i ∈ s then 1 else 0
  have hu : Summable u := by
    apply summable_of_hasFiniteSupport
    apply s.finite_toSet.subset
    intro i hi
    by_contra hn
    exact hi (by dsimp [u]; rw [if_neg (show i ∉ s from hn)])
  have hup : ∀ i, 0 ≤ u i := by intro i; dsimp [u]; split_ifs <;> norm_num
  let g : E → ℝ := fun x => ∑ i ∈ s, ‖f i x‖
  have hg : ContinuousOn g U := continuousOn_finset_sum s (fun i _ => (hf i).norm)
  apply normallySummableOn_of_continuous_majorant hU hu hup hg
  intro i x hx
  by_cases hi : i ∈ s
  · simp only [u, hi, if_true, one_mul]
    exact Finset.single_le_sum (f := fun i => ‖f i x‖) (fun _ _ => norm_nonneg _) hi
  · simp only [u, hi, if_false, hz i hi, norm_zero, zero_mul]
    exact le_rfl

end Hilbert16.MixedLayers.MixedSepExpansion
