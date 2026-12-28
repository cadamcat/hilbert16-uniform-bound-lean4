import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Complex.Basic
/-! # A tube about a real ray inside an open set

An open set of the plane which contains a real ray contains a tube about it whose depth is a continuous function,
positive on the ray.
Source: `02-flags.tex:581–634`; `04-calculus.tex:675–687`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric

theorem exists_tubeDepth {U : Set ℂ} (openU : IsOpen U) {s : ℝ} (ray : ∀ u : ℝ, s < u → (u : ℂ) ∈ U) :
    ∃ δ : ℝ → ℝ, Continuous δ ∧ (∀ u, s < u → 0 < δ u) ∧
      ∀ u v : ℝ, s < u → |v| < δ u → (u : ℂ) + Complex.I * (v : ℂ) ∈ U := by
  by_cases empty : (Uᶜ).Nonempty
  · refine ⟨fun u => min 1 (infDist (u : ℂ) Uᶜ / 2), ?_, ?_, ?_⟩
    · exact continuous_const.min ((continuous_infDist_pt (Uᶜ)).comp Complex.continuous_ofReal |>.div_const 2)
    · intro u hu
      have pos : 0 < infDist (u : ℂ) Uᶜ :=
        (openU.isClosed_compl.notMem_iff_infDist_pos empty).mp (fun h => h (ray u hu))
      exact lt_min one_pos (half_pos pos)
    · intro u v hu hv
      by_contra outside
      have le := infDist_le_dist_of_mem (x := (u : ℂ)) (show (u : ℂ) + Complex.I * (v : ℂ) ∈ Uᶜ from outside)
      have dist_eq : dist (u : ℂ) ((u : ℂ) + Complex.I * (v : ℂ)) = |v| := by
        rw [Complex.dist_eq]
        simp
      rw [dist_eq] at le
      have half : |v| < infDist (u : ℂ) Uᶜ / 2 := hv.trans_le (min_le_right _ _)
      have nonneg := abs_nonneg v
      linarith
  · refine ⟨fun _ => 1, continuous_const, fun _ _ => one_pos, fun u v _ _ => ?_⟩
    by_contra outside
    exact empty ⟨_, outside⟩

end Hilbert16.CleanRoom
