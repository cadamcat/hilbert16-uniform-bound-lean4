import Hilbert16.FlagSequences.SuffixAffine
import Hilbert16.Separation.HeightRegimes
/-! # Exponential bounds along leading-child chains -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Filter Hilbert16.FlagSequences
open scoped Topology

private theorem exp_ratio_of_small_log {ι : Type} {l : Filter ι} {a W : ι → ℝ}
    (diverges : Tendsto W l atTop) (small : Tendsto (fun t => a t / W t) l (𝓝 0)) :
    Tendsto (fun t => Real.exp (a t) / Real.exp (W t)) l (𝓝 0) := by
  have one : Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
  have gapRatio : Tendsto (fun t => (W t - a t) / W t) l (𝓝 1) := by
    apply (show Tendsto (fun t => 1 - a t / W t) l (𝓝 1) from
      by simpa only [sub_zero] using one.sub small).congr'
    filter_upwards [diverges.eventually_gt_atTop 0] with t ht
    rw [sub_div, div_self ht.ne']
  have gap := divergent_of_positive_ratio diverges zero_lt_one gapRatio
  refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp gap)).congr ?_
  intro t
  simp only [Function.comp_def, neg_sub, Real.exp_sub]

/-- The scale at the beginning of a leading-child chain is negligible
relative to the tower of the same height starting at the square of
the terminal scale. The estimates read the actual leading logarithm
at each step. Source: 02-flags.tex:232–247,321–336. -/
theorem leading_chain_tower_ratio {ι : Type} {l : Filter ι} (length : ℕ)
    (scale : Fin (length + 1) → ι → ℝ)
    (positive : ∀ j t, 0 < scale j t)
    (diverges : ∀ j, Tendsto (scale j) l atTop)
    (leading : ∀ j : Fin length, ∃ c : ℝ,
      Tendsto (fun t => Real.log (scale j.castSucc t) / scale j.succ t) l (𝓝 c)) :
    Tendsto (fun t => scale 0 t / (Real.exp^[length]) (scale (Fin.last length) t ^ 2))
      l (𝓝 0) := by
  induction length with
  | zero =>
    have index : Fin.last 0 = (0 : Fin (0 + 1)) := Fin.ext rfl
    refine (tendsto_inv_atTop_zero.comp (diverges 0)).congr fun t => ?_
    simp only [index, Function.iterate_zero, id_eq, Function.comp_def]
    field_simp [(positive 0 t).ne']
  | succ length ih =>
    let tail : Fin (length + 1) → ι → ℝ := fun j => scale j.succ
    have links (j : Fin length) : ∃ c : ℝ,
        Tendsto (fun t => Real.log (tail j.castSucc t) / tail j.succ t) l (𝓝 c) := by
      have index : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
      simpa only [tail, index] using leading j.succ
    let terminal : Fin ((length + 1) + 1) := Fin.last (length + 1)
    let W : ι → ℝ := fun t => (Real.exp^[length]) (scale terminal t ^ 2)
    have tailSmall : Tendsto (fun t => scale (1 : Fin (length + 2)) t / W t) l (𝓝 0) := by
      have first : (0 : Fin (length + 1)).succ = (1 : Fin (length + 2)) := Fin.ext rfl
      have last : (Fin.last length).succ = terminal := Fin.ext rfl
      simpa only [tail, first, last, W] using
        ih tail (fun j => positive j.succ) (fun j => diverges j.succ) links
    obtain ⟨c, head⟩ := leading (0 : Fin (length + 1))
    have headSmall : Tendsto (fun t => Real.log (scale 0 t) / W t) l (𝓝 0) := by
      have first : (0 : Fin (length + 1)).castSucc = (0 : Fin (length + 2)) := Fin.ext rfl
      have second : (0 : Fin (length + 1)).succ = (1 : Fin (length + 2)) := Fin.ext rfl
      have ratio : Tendsto (fun t => Real.log (scale 0 t) / scale 1 t) l (𝓝 c) := by
        simpa only [first, second] using head
      refine (show Tendsto (fun t => (Real.log (scale 0 t) / scale 1 t) * (scale 1 t / W t))
        l (𝓝 0) from by simpa only [mul_zero] using ratio.mul tailSmall).congr fun t => ?_
      field_simp [(positive 1 t).ne']
    have square : Tendsto (fun t => scale terminal t ^ 2) l atTop := by
      apply tendsto_atTop_mono' l ?_ (diverges terminal)
      filter_upwards [(diverges terminal).eventually_ge_atTop 1] with t ht
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (positive terminal t).le]
    have wDiverges : Tendsto W l atTop :=
      Hilbert16.Separation.tendsto_exp_iterate_atTop square length
    have h := exp_ratio_of_small_log wDiverges headSmall
    refine h.congr fun t => ?_
    rw [Real.exp_log (positive 0 t), Function.iterate_succ_apply']

#print axioms leading_chain_tower_ratio

end Hilbert16.LocalElimination
