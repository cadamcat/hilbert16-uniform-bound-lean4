import Hilbert16.Separation.CoerciveShift
import Hilbert16.Separation.ExponentialBarrier
import Hilbert16.Separation.GrowthMaximum
/-!
Eventual angular confinement suffices for maximum principles on the
original unbounded domain. Constant shifts make the exponential barriers
nonnegative on its bounded portion, while compactness restores the
growth bounds there. Source: §3, lines 855–886.
-/

open Set Filter Complex
open scoped Topology

namespace Hilbert16.Separation

/-- An eventual angular margin transfers coordinate coercivity to the
real part of the exponential barrier on the unchanged domain. -/
theorem exponentialBarrier_comp_coercive_of_eventual_angle
    {U : Set ℂ} {φ : ℂ → ℂ} {a center θ : ℝ}
    (ha : 0 < a) (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (hangle : ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ → |a * ((φ w).im - center)| ≤ θ)
    (hproper : ∀ T : ℝ, ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ → T ≤ (φ w).re) :
    ∀ T : ℝ, ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ →
      T ≤ (exponentialBarrier a center (φ w)).re := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], hθ⟩
  obtain ⟨angleRadius, hangleRadius⟩ := hangle
  intro T
  have hlimit : Tendsto (fun X : ℝ => Real.cos θ * Real.exp (a * X)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).const_mul_atTop hc
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hlimit.eventually (eventually_ge_atTop T))
  obtain ⟨coordinateRadius, hcoordinate⟩ := hproper X
  refine ⟨max angleRadius coordinateRadius, ?_⟩
  intro w hw hnorm
  exact (hX _ (hcoordinate w hw ((le_max_right _ _).trans hnorm))).trans
    (exponentialBarrier_re_lower hθ
      (hangleRadius w hw ((le_max_left _ _).trans hnorm))).1

/-- A bounded holomorphic function obeys its boundary bound when the
coordinate has a positive exponential barrier only outside a bounded
set. The preliminary bound disappears on the same domain. -/
theorem norm_le_of_bounded_in_eventual_coordinate
    {U : Set ℂ} {f φ : ℂ → ℂ} {a center θ C M : ℝ}
    (hf : DiffContOnCl ℂ f U) (hφ : DiffContOnCl ℂ φ U)
    (ha : 0 < a) (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hangle : ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ → |a * ((φ w).im - center)| ≤ θ)
    (hproper : ∀ T : ℝ, ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ → T ≤ (φ w).re)
    (hbound : ∀ w ∈ closure U, ‖f w‖ ≤ M)
    (hfront : ∀ w ∈ frontier U, ‖f w‖ ≤ C)
    {z : ℂ} (hz : z ∈ U) : ‖f z‖ ≤ C := by
  let p : ℂ → ℂ := fun w => exponentialBarrier a center (φ w)
  have hp : DiffContOnCl ℂ p U :=
    Complex.differentiable_exp.comp_diffContOnCl
      ((hφ.sub_const ((center : ℂ) * I)).const_smul (a : ℂ))
  exact norm_le_of_bounded_of_coercive_holomorphic_barrier hf hp hC hM hbound hfront
    (exponentialBarrier_comp_coercive_of_eventual_angle ha hθ0 hθ hangle hproper) hz

/-- Eventual angular confinement and a tail logarithmic growth bound
of order exp(Re coordinate) imply the full boundary bound. The angular
start, growth constants and compact initial portion do not enter it. -/
theorem norm_le_of_exp_exp_growth_in_eventual_coordinate
    {U : Set ℂ} {f φ : ℂ → ℂ} {a center θ A B C : ℝ}
    (hf : DiffContOnCl ℂ f U) (hφ : DiffContOnCl ℂ φ U)
    (ha : 1 < a) (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hangle : ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ → |a * ((φ w).im - center)| ≤ θ)
    (hproper : ∀ T : ℝ, ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ → T ≤ (φ w).re)
    (hgrowth : ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ →
      ‖f w‖ ≤ A * Real.exp (B * Real.exp (φ w).re))
    (hfront : ∀ w ∈ frontier U, ‖f w‖ ≤ C)
    {z : ℂ} (hz : z ∈ U) : ‖f z‖ ≤ C := by
  let p : ℂ → ℂ := fun w => exponentialBarrier a center (φ w)
  have hp : DiffContOnCl ℂ p U :=
    Complex.differentiable_exp.comp_diffContOnCl
      ((hφ.sub_const ((center : ℂ) * I)).const_smul (a : ℂ))
  have hproperp := exponentialBarrier_comp_coercive_of_eventual_angle
    (by linarith : 0 < a) hθ0 hθ hangle hproper
  obtain ⟨D, hD, hpShift, hpos, hproperShift⟩ :=
    exists_nonnegative_coercive_holomorphic_shift hp hproperp
  apply norm_le_of_subexponential_of_holomorphic_barrier hf hpShift hC
    ?_ hfront hpos hproperShift hz
  intro ε hε
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], hθ⟩
  obtain ⟨M, hM, hscalar⟩ := exists_exp_exp_growth_bound ha hc hA hB hε
  obtain ⟨angleRadius, hangleRadius⟩ := hangle
  obtain ⟨growthRadius, hgrowthRadius⟩ := hgrowth
  have htail (w : ℂ) (hw : w ∈ closure U) (hnorm : max angleRadius growthRadius ≤ ‖w‖) :
      ‖f w‖ ≤ M * Real.exp (ε * (p w + (D : ℂ)).re) := by
    have hlower := (exponentialBarrier_re_lower hθ
      (hangleRadius w hw ((le_max_left _ _).trans hnorm))).1
    have hshiftLower : Real.cos θ * Real.exp (a * (φ w).re) ≤ (p w + (D : ℂ)).re := by
      simp only [Complex.add_re, Complex.ofReal_re]
      change Real.cos θ * Real.exp (a * (φ w).re) ≤ (exponentialBarrier a center (φ w)).re + D
      linarith
    exact (hgrowthRadius w hw ((le_max_right _ _).trans hnorm)).trans
      (hscalar (φ w).re (p w + (D : ℂ)).re hshiftLower)
  exact exists_global_exponential_bound_of_tail isClosed_closure hf.continuousOn
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hpShift.continuousOn)) hM htail

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exponentialBarrier_comp_coercive_of_eventual_angle
#print axioms Hilbert16.Separation.norm_le_of_bounded_in_eventual_coordinate
#print axioms Hilbert16.Separation.norm_le_of_exp_exp_growth_in_eventual_coordinate
