import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Hilbert16.OneRateLayers.ComparisonDefs
/-!
# Uniqueness for Lipschitz Volterra equations
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `σ ↦ G σ (u σ)` is continuous on `[0,1]` (`hGc.comp`), so by FTC (`intervalIntegral.integral_hasDerivWithinAt_right` or `hasDerivWithinAt_integral_of_continuousOn`) `u` has derivative `G t (u t)` within `Icc 0 1` at every `t ∈ Ico 0 1`; same for `v`; `u 0 = v 0 = y₀` (`intervalIntegral.integral_same`). Apply `ODE_solution_unique_of_mem_Icc_right` with `v t := G t`, `s t := Ω` (`LipschitzOnWith` from `hL`, `L` replaced by `max L 0` as an `NNReal`), or Gronwall `norm_le_gronwallBound_of_norm_deriv_right_le` for `u - v` with `δ = ε = 0` (`gronwallBound_ε0_δ0`). -/
private lemma volterra_hasDerivWithinAt_Ici {Ω : Set ℂ} {G : ℝ → ℂ → ℂ} {y₀ : ℂ} {w : ℝ → ℂ}
    (hGc : ContinuousOn (fun x : ℝ × ℂ => G x.1 x.2) (Icc 0 1 ×ˢ Ω))
    (hw : ContinuousOn w (Icc 0 1))
    (hwΩ : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ Ω)
    (hwe : ∀ t ∈ Icc (0 : ℝ) 1, w t = y₀ + ∫ σ in (0 : ℝ)..t, G σ (w σ)) :
    ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt w (G t (w t)) (Ici t) t := by
  have hGw : ContinuousOn (fun σ => G σ (w σ)) (Icc 0 1) :=
    hGc.comp (continuousOn_id.prodMk hw) (fun σ hσ => mk_mem_prod hσ (hwΩ σ hσ))
  intro t ht
  have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
  have : Fact (t ∈ Icc (0 : ℝ) 1) := ⟨ht_icc⟩
  have h_int : HasDerivWithinAt (fun s => ∫ σ in (0 : ℝ)..s, G σ (w σ)) (G t (w t)) (Icc 0 1) t :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hGw.mono (Icc_subset_Icc_right ht_icc.2)).intervalIntegrable_of_Icc ht_icc.1)
      (hGw.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hGw t ht_icc)
  have hw_icc : HasDerivWithinAt w (G t (w t)) (Icc 0 1) t :=
    (h_int.const_add y₀).congr hwe (hwe t ht_icc)
  refine hw_icc.mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio 1, isOpen_Iio.mem_nhds ht.2, fun x hx => ⟨ht.1.trans hx.2, hx.1.le⟩⟩

/-- Two continuous solutions in a Lipschitz region of the same Volterra equation agree on the unit interval. -/
theorem volterra_unique {Ω : Set ℂ} {G : ℝ → ℂ → ℂ} {L : ℝ} {y₀ : ℂ} {u v : ℝ → ℂ}
    (hGc : ContinuousOn (fun x : ℝ × ℂ => G x.1 x.2) (Icc 0 1 ×ˢ Ω))
    (hL : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ω, ∀ y' ∈ Ω, ‖G σ y - G σ y'‖ ≤ L * ‖y - y'‖)
    (hu : ContinuousOn u (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1))
    (huΩ : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Ω) (hvΩ : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ Ω)
    (hue : ∀ t ∈ Icc (0 : ℝ) 1, u t = y₀ + ∫ σ in (0 : ℝ)..t, G σ (u σ))
    (hve : ∀ t ∈ Icc (0 : ℝ) 1, v t = y₀ + ∫ σ in (0 : ℝ)..t, G σ (v σ)) :
    ∀ t ∈ Icc (0 : ℝ) 1, u t = v t := by
  have hu_deriv := volterra_hasDerivWithinAt_Ici hGc hu huΩ hue
  have hv_deriv := volterra_hasDerivWithinAt_Ici hGc hv hvΩ hve
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hu0 : u 0 = y₀ := by rw [hue 0 h0, intervalIntegral.integral_same, add_zero]
  have hv0 : v 0 = y₀ := by rw [hve 0 h0, intervalIntegral.integral_same, add_zero]
  have huv0 : (fun s => u s - v s) 0 = 0 := by simp [hu0, hv0]
  have h_diff_deriv : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun s => u s - v s) (G t (u t) - G t (v t)) (Ici t) t :=
    fun t ht => (hu_deriv t ht).sub (hv_deriv t ht)
  have h_bound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖G t (u t) - G t (v t)‖ ≤ L * ‖(fun s => u s - v s) t‖ :=
    fun t ht => hL t (Ico_subset_Icc_self ht) (u t) (huΩ t (Ico_subset_Icc_self ht))
      (v t) (hvΩ t (Ico_subset_Icc_self ht))
  have h_zero : ∀ t ∈ Icc (0 : ℝ) 1, (fun s => u s - v s) t = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (hu.sub hv) h_diff_deriv huv0 h_bound
  intro t ht
  exact sub_eq_zero.mp (h_zero t ht)

end Hilbert16.OneRateLayers
