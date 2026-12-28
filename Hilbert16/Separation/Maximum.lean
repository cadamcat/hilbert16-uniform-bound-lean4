import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-!
Maximum principles for separation estimates. The holomorphic barrier formulation
applies to unbounded domains after boundedness of the function has been established;
see §3, the proof of the weighted maximum estimate, lines 855–886.
-/

open Set Filter Metric
open scoped Topology

namespace Hilbert16.Separation

private theorem norm_le_of_frontier_of_tail
    {U : Set ℂ} {f : ℂ → ℂ} {C : ℝ}
    (hf : DiffContOnCl ℂ f U) (hC : 0 ≤ C)
    (hfront : ∀ z ∈ frontier U, ‖f z‖ ≤ C)
    (htail : ∀ η : ℝ, 0 < η → ∃ R : ℝ,
      ∀ z ∈ closure U, R ≤ ‖z‖ → ‖f z‖ ≤ η)
    {z : ℂ} (hz : z ∈ U) : ‖f z‖ ≤ C := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro D hD
  obtain ⟨R, hR⟩ := htail D (hC.trans_lt hD)
  let S := max R (‖z‖ + 1)
  have hS : 0 < S := lt_of_lt_of_le (by positivity : 0 < ‖z‖ + 1) (le_max_right _ _)
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset inter_subset_right) (hf.mono inter_subset_left)
    (U := U ∩ ball 0 S)
  · intro w hw
    rcases frontier_inter_subset U (ball 0 S) hw with hw | hw
    · exact (hfront w hw.1).trans hD.le
    · have hwS : ‖w‖ = S := by
        simpa only [frontier_ball (0 : ℂ) hS.ne', mem_sphere, dist_zero_right] using hw.2
      exact hR w hw.1 ((le_max_left _ _).trans_eq hwS.symm)
  · apply subset_closure
    exact ⟨hz, by simpa only [mem_ball, dist_zero_right] using
      (lt_add_one ‖z‖).trans_le (le_max_right R (‖z‖ + 1))⟩

/-- A bounded holomorphic function is bounded by its boundary values on an unbounded
domain admitting a holomorphic barrier with nonnegative, coercive real part.
The bound does not depend on the preliminary bound `M`. -/
theorem norm_le_of_bounded_of_holomorphic_barrier
    {U : Set ℂ} {f p : ℂ → ℂ} {C M : ℝ}
    (hf : DiffContOnCl ℂ f U) (hp : DiffContOnCl ℂ p U)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hbound : ∀ z ∈ closure U, ‖f z‖ ≤ M)
    (hfront : ∀ z ∈ frontier U, ‖f z‖ ≤ C)
    (hpos : ∀ z ∈ closure U, 0 ≤ (p z).re)
    (hproper : ∀ B : ℝ, ∃ R : ℝ,
      ∀ z ∈ closure U, R ≤ ‖z‖ → B ≤ (p z).re)
    {z : ℂ} (hz : z ∈ U) : ‖f z‖ ≤ C := by
  have hweighted : ∀ ε : ℝ, 0 < ε →
      ‖f z‖ * Real.exp (-ε * (p z).re) ≤ C := by
    intro ε hε
    let g : ℂ → ℂ := fun w => Complex.exp ((-ε : ℂ) * p w) * f w
    have hg : DiffContOnCl ℂ g U := by
      exact ((Complex.differentiable_exp.comp_diffContOnCl
        (hp.const_smul (-ε : ℂ))).smul hf)
    have hnorm : ∀ w : ℂ, ‖g w‖ = ‖f w‖ * Real.exp (-ε * (p w).re) := by
      intro w
      simp [g, Complex.norm_exp, Complex.mul_re, mul_comm]
    have hgfront : ∀ w ∈ frontier U, ‖g w‖ ≤ C := by
      intro w hw
      rw [hnorm]
      calc
        ‖f w‖ * Real.exp (-ε * (p w).re) ≤ ‖f w‖ * 1 := by
          gcongr
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr hε.le) (hpos w (frontier_subset_closure hw)))
        _ ≤ C := by simpa only [mul_one] using hfront w hw
    have hgtail : ∀ η : ℝ, 0 < η → ∃ R : ℝ,
        ∀ w ∈ closure U, R ≤ ‖w‖ → ‖g w‖ ≤ η := by
      intro η hη
      have hlim : Tendsto (fun B : ℝ => M * Real.exp (-(ε * B))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => M) atTop (𝓝 M)).mul
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_id.const_mul_atTop hε))
      obtain ⟨B, hB⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hη))
      obtain ⟨R, hR⟩ := hproper B
      refine ⟨R, fun w hw hwR => ?_⟩
      rw [hnorm]
      calc
        ‖f w‖ * Real.exp (-ε * (p w).re) ≤ M * Real.exp (-(ε * B)) := by
          gcongr
          · exact hbound w hw
          · nlinarith [hR w hw hwR]
        _ ≤ η := (hB B le_rfl).le
    rw [← hnorm]
    exact norm_le_of_frontier_of_tail hg hC hgfront hgtail hz
  have hlim : Tendsto (fun ε : ℝ => ‖f z‖ * Real.exp (-ε * (p z).re))
      (𝓝[>] 0) (𝓝 ‖f z‖) := by
    have hcont : Continuous (fun ε : ℝ => ‖f z‖ * Real.exp (-ε * (p z).re)) := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hweighted ε hε)

end Hilbert16.Separation

#print axioms Hilbert16.Separation.norm_le_of_bounded_of_holomorphic_barrier
