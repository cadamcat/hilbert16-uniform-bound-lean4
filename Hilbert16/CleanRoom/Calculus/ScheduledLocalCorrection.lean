import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.RateDefects
/-! # Uniform Cauchy correction in a lateral strip

The domain can depend on the target and on the two vertical cuts.
The same numerical start suffices for all subdomains of the strip.
Source: `03-separation.tex:337–377,435–499,1355–1374`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Separation
open scoped Topology

/-- Only the actual defect on the open domain is extended by zero. -/
theorem localCorrection {K η : ℝ} (nonneg : 0 ≤ K) (small : 0 < η) :
    ∃ start : ℝ, ∀ {U : Set ℂ} {f : ℂ → ℂ}, IsOpen U → ContDiffOn ℝ 1 f U →
      ContinuousOn f (closure U) →
      (∀ z ∈ U, start < z.re ∧ |z.im| ≤ 1) →
      (∀ z ∈ U, ‖pathDefect f z‖ ≤ K * Real.exp (-z.re)) →
      ∃ g : ℂ → ℂ, DiffContOnCl ℂ g U ∧ ∀ z, ‖g z - f z‖ ≤ η := by
  obtain ⟨C, _, correct⟩ := exists_zeroExtendedPathDefect_correction_bound
  have tends : Tendsto (fun u : ℝ => C * (1 + (1 - (-1))) * K * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (C * (1 + (1 - (-1))) * K)
  obtain ⟨start, enough⟩ := (tends.eventually (eventually_le_nhds small)).exists
  refine ⟨start, fun {U f} openU smooth cont strip defect => ?_⟩
  obtain ⟨_, hol, continuous, bound, _⟩ := correct U f (-1) 1 start K openU smooth (by norm_num) nonneg
    (fun z hz => ⟨(strip z hz).1, abs_le.mp (strip z hz).2⟩) defect
  refine ⟨_, ⟨hol, cont.sub continuous.continuousOn⟩, fun z => ?_⟩
  rw [sub_right_comm, sub_self, zero_sub, norm_neg]
  exact (bound z).trans enough

#print axioms localCorrection

end Hilbert16.CleanRoom.Route
