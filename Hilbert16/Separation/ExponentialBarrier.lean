import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Hilbert16.Separation.GrowthMaximum
/-!
Rotated exponential barriers for the maximum principle in holomorphic coordinates.
Their real parts dominate logarithmic growth of order exp(X) on half-domains
whose coordinate angles have a fixed margin from the zeros of the cosine.
See §3, the proof of the weighted maximum estimate, lines 855–886.
-/

open Set Filter Complex
open scoped Topology

namespace Hilbert16.Separation

/-- A holomorphic barrier centered on the horizontal line of height `center`. -/
noncomputable def exponentialBarrier (a center : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((a : ℂ) * (z - (center : ℂ) * I))

/-- The exponential barrier is entire. -/
theorem analyticAt_exponentialBarrier (a center : ℝ) (z : ℂ) :
    AnalyticAt ℂ (exponentialBarrier a center) z := by
  unfold exponentialBarrier
  fun_prop

/-- Its real part is harmonic after any holomorphic coordinate pullback. -/
theorem harmonicOnNhd_exponentialBarrier_comp (a center : ℝ)
    {φ : ℂ → ℂ} {U : Set ℂ} (hφ : AnalyticOnNhd ℂ φ U) :
    InnerProductSpace.HarmonicOnNhd
      (fun w => (exponentialBarrier a center (φ w)).re) U := by
  intro w hw
  exact ((analyticAt_exponentialBarrier a center (φ w)).comp (hφ w hw)).harmonicAt_re

/-- The real part is the rotated exponential-cosine barrier. -/
theorem exponentialBarrier_re (a center : ℝ) (z : ℂ) :
    (exponentialBarrier a center z).re =
      Real.exp (a * z.re) * Real.cos (a * (z.im - center)) := by
  simp [exponentialBarrier, Complex.exp_re, Complex.mul_re, Complex.mul_im]

/-- An angular margin gives a positive multiple of the full exponential rate. -/
theorem exponentialBarrier_re_lower {a center θ : ℝ} {z : ℂ}
    (hθ : θ < Real.pi / 2) (hy : |a * (z.im - center)| ≤ θ) :
    Real.cos θ * Real.exp (a * z.re) ≤ (exponentialBarrier a center z).re ∧
      0 < Real.cos θ := by
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans hy
  have hcos : Real.cos θ ≤ Real.cos (a * (z.im - center)) := by
    rw [← Real.cos_abs (a * (z.im - center))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [Real.pi_pos]) hy
  constructor
  · rw [exponentialBarrier_re]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩

/-- Coercivity of the real coordinate transfers to an exponential barrier when
the coordinate angles stay a fixed distance from the cosine zeros. -/
theorem exponentialBarrier_comp_coercive
    {U : Set ℂ} {φ : ℂ → ℂ} {a center θ : ℝ}
    (ha : 0 < a) (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (hangle : ∀ w ∈ closure U, |a * ((φ w).im - center)| ≤ θ)
    (hproper : ∀ T : ℝ, ∃ R : ℝ,
      ∀ w ∈ closure U, R ≤ ‖w‖ → T ≤ (φ w).re) :
    ∀ T : ℝ, ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ →
      T ≤ (exponentialBarrier a center (φ w)).re := by
  have hc : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  intro T
  have hlim : Tendsto (fun X : ℝ => Real.cos θ * Real.exp (a * X)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop ha)).const_mul_atTop hc
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp (hlim.eventually (eventually_ge_atTop T))
  obtain ⟨R, hR⟩ := hproper X0
  exact ⟨R, fun w hw hwR => (hX0 _ (hR w hw hwR)).trans
    (exponentialBarrier_re_lower hθ (hangle w hw)).1⟩

theorem exists_exp_exp_growth_bound
    {a c A B ε : ℝ} (ha : 1 < a) (hc : 0 < c) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X P : ℝ, c * Real.exp (a * X) ≤ P →
      A * Real.exp (B * Real.exp X) ≤ M * Real.exp (ε * P) := by
  have hlim : Tendsto (fun X : ℝ => ε * c * Real.exp ((a - 1) * X)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (sub_pos.mpr ha))).const_mul_atTop (mul_pos hε hc)
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp (hlim.eventually (eventually_ge_atTop B))
  refine ⟨A * Real.exp (B * Real.exp X0), by positivity, fun X P hP => ?_⟩
  have hP0 : 0 ≤ P := (by positivity : 0 ≤ c * Real.exp (a * X)).trans hP
  have hexponent : B * Real.exp X ≤ B * Real.exp X0 + ε * P := by
    rcases le_total X X0 with hX | hX
    · have hlow : B * Real.exp X ≤ B * Real.exp X0 := by
        gcongr
      exact hlow.trans (le_add_of_nonneg_right (mul_nonneg hε.le hP0))
    · have hexp : Real.exp ((a - 1) * X) * Real.exp X = Real.exp (a * X) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hhigh : B * Real.exp X ≤ ε * (c * Real.exp (a * X)) := by
        calc
          B * Real.exp X ≤
              (ε * c * Real.exp ((a - 1) * X)) * Real.exp X :=
            mul_le_mul_of_nonneg_right (hX0 X hX) (Real.exp_pos _).le
          _ = ε * (c * Real.exp (a * X)) := by
            rw [mul_assoc (ε * c), hexp]
            ring
      exact (hhigh.trans (mul_le_mul_of_nonneg_left hP hε.le)).trans
        (le_add_of_nonneg_left (mul_nonneg hB (Real.exp_pos _).le))
  calc
    A * Real.exp (B * Real.exp X) ≤
        A * Real.exp (B * Real.exp X0 + ε * P) := by
      gcongr
    _ = (A * Real.exp (B * Real.exp X0)) * Real.exp (ε * P) := by
      rw [Real.exp_add, mul_assoc]

/-- A boundary bound propagates through a holomorphic logarithmic coordinate with
logarithmic growth of order exp(Re φ). The coordinate can fail to be injective.
The constants `A` and `B` in the growth bound disappear from the conclusion. -/
theorem norm_le_of_exp_exp_growth_in_coordinate
    {U : Set ℂ} {f φ : ℂ → ℂ} {a center θ A B C : ℝ}
    (hf : DiffContOnCl ℂ f U) (hφ : DiffContOnCl ℂ φ U)
    (ha : 1 < a) (hθ : θ < Real.pi / 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hangle : ∀ w ∈ closure U, |a * ((φ w).im - center)| ≤ θ)
    (hproper : ∀ T : ℝ, ∃ R : ℝ,
      ∀ w ∈ closure U, R ≤ ‖w‖ → T ≤ (φ w).re)
    (hgrowth : ∀ w ∈ closure U,
      ‖f w‖ ≤ A * Real.exp (B * Real.exp (φ w).re))
    (hfront : ∀ w ∈ frontier U, ‖f w‖ ≤ C)
    {z : ℂ} (hz : z ∈ U) : ‖f z‖ ≤ C := by
  let p : ℂ → ℂ := fun w => exponentialBarrier a center (φ w)
  have hp : DiffContOnCl ℂ p U :=
    Complex.differentiable_exp.comp_diffContOnCl
      ((hφ.sub_const ((center : ℂ) * I)).const_smul (a : ℂ))
  have hlower : ∀ w ∈ closure U,
      Real.cos θ * Real.exp (a * (φ w).re) ≤ (p w).re := by
    intro w hw
    exact (exponentialBarrier_re_lower hθ (hangle w hw)).1
  have hc : 0 < Real.cos θ :=
    (exponentialBarrier_re_lower hθ (hangle z (subset_closure hz))).2
  have hpos : ∀ w ∈ closure U, 0 ≤ (p w).re := by
    intro w hw
    exact (mul_pos hc (Real.exp_pos _)).le.trans (hlower w hw)
  have hproperp : ∀ T : ℝ, ∃ R : ℝ,
      ∀ w ∈ closure U, R ≤ ‖w‖ → T ≤ (p w).re := by
    exact exponentialBarrier_comp_coercive (by linarith : 0 < a)
      ((abs_nonneg _).trans (hangle z (subset_closure hz))) hθ hangle hproper
  apply norm_le_of_subexponential_of_holomorphic_barrier hf hp hC
    ?_ hfront hpos hproperp hz
  intro ε hε
  obtain ⟨M, hM, hMbound⟩ := exists_exp_exp_growth_bound ha hc hA hB hε
  exact ⟨M, hM, fun w hw => (hgrowth w hw).trans
    (hMbound (φ w).re (p w).re (hlower w hw))⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.analyticAt_exponentialBarrier
#print axioms Hilbert16.Separation.harmonicOnNhd_exponentialBarrier_comp
#print axioms Hilbert16.Separation.exponentialBarrier_re
#print axioms Hilbert16.Separation.exponentialBarrier_re_lower
#print axioms Hilbert16.Separation.exponentialBarrier_comp_coercive
#print axioms Hilbert16.Separation.norm_le_of_exp_exp_growth_in_coordinate
