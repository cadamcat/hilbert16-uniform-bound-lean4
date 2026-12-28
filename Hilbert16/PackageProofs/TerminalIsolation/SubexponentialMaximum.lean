import Hilbert16.Separation.Maximum
/-!
The maximum principle with subexponential growth relative to a holomorphic barrier.
This supplies the unbounded-domain argument for preliminary boundedness in §3,
the proof of the weighted maximum estimate, lines 855–876.
-/

open Set Filter
open Hilbert16.Separation (norm_le_of_bounded_of_holomorphic_barrier)
open scoped Topology

namespace Hilbert16.PackageProofs.TerminalIsolation

/-- Boundary bounds propagate to an unbounded domain when a holomorphic barrier has
nonnegative coercive real part and the function has subexponential growth relative
to that real part. The constants in the growth bounds disappear from the conclusion. -/
theorem norm_le_of_subexponential_of_holomorphic_barrier
    {U : Set ℂ} {f p : ℂ → ℂ} {C : ℝ}
    (hf : DiffContOnCl ℂ f U) (hp : DiffContOnCl ℂ p U)
    (hC : 0 ≤ C)
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧
      ∀ w ∈ closure U, ‖f w‖ ≤ M * Real.exp (ε * (p w).re))
    (hfront : ∀ w ∈ frontier U, ‖f w‖ ≤ C)
    (hpos : ∀ w ∈ closure U, 0 ≤ (p w).re)
    (hproper : ∀ B : ℝ, ∃ R : ℝ,
      ∀ w ∈ closure U, R ≤ ‖w‖ → B ≤ (p w).re)
    {z : ℂ} (hz : z ∈ U) : ‖f z‖ ≤ C := by
  have hweighted : ∀ ε : ℝ, 0 < ε →
      ‖f z‖ * Real.exp (-ε * (p z).re) ≤ C := by
    intro ε hε
    obtain ⟨M, hM, hMbound⟩ := hgrowth ε hε
    let g : ℂ → ℂ := fun w => Complex.exp ((-ε : ℂ) * p w) * f w
    have hg : DiffContOnCl ℂ g U := by
      exact ((Complex.differentiable_exp.comp_diffContOnCl
        (hp.const_smul (-ε : ℂ))).smul hf)
    have hnorm : ∀ w : ℂ, ‖g w‖ = ‖f w‖ * Real.exp (-ε * (p w).re) := by
      intro w
      simp [g, Complex.norm_exp, Complex.mul_re, mul_comm]
    have hgbound : ∀ w ∈ closure U, ‖g w‖ ≤ M := by
      intro w hw
      rw [hnorm]
      calc
        ‖f w‖ * Real.exp (-ε * (p w).re) ≤
            (M * Real.exp (ε * (p w).re)) * Real.exp (-ε * (p w).re) :=
          mul_le_mul_of_nonneg_right (hMbound w hw) (Real.exp_pos _).le
        _ = M := by
          rw [mul_assoc, ← Real.exp_add,
            show ε * (p w).re + -ε * (p w).re = 0 by ring,
            Real.exp_zero, mul_one]
    have hgfront : ∀ w ∈ frontier U, ‖g w‖ ≤ C := by
      intro w hw
      rw [hnorm]
      calc
        ‖f w‖ * Real.exp (-ε * (p w).re) ≤ ‖f w‖ * 1 := by
          gcongr
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr hε.le) (hpos w (frontier_subset_closure hw)))
        _ ≤ C := by simpa only [mul_one] using hfront w hw
    rw [← hnorm]
    exact norm_le_of_bounded_of_holomorphic_barrier hg hp hC hM hgbound
      hgfront hpos hproper hz
  have hlim : Tendsto (fun ε : ℝ => ‖f z‖ * Real.exp (-ε * (p z).re))
      (𝓝[>] 0) (𝓝 ‖f z‖) := by
    have hcont : Continuous (fun ε : ℝ => ‖f z‖ * Real.exp (-ε * (p z).re)) := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hweighted ε hε)

end Hilbert16.PackageProofs.TerminalIsolation
