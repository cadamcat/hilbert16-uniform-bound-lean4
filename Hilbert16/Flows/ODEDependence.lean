import Mathlib.MeasureTheory.Function.Jacobian
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-! # Analytic dependence of an ODE transfer near a compact trajectory -/

noncomputable section

open Set

namespace Hilbert16.Blueprint.Packages

/-- Solutions of a real-analytic parameter-dependent ODE near a known trajectory on `[0, 1]`
exist on `[0, 1]` and depend analytically on parameter, initial state and time. -/
theorem analytic_ode_dependence_proof (a n : ℕ)
    (D : Set (Space a × ℝ × Space n)) (hD : IsOpen D)
    (f : Space a × ℝ × Space n → Space n) (hf : AnalyticOnNhd ℝ f D)
    (p₀ : Space a) (z : ℝ → Space n)
    (hroom : ∀ t ∈ Icc (0 : ℝ) 1, (p₀, t, z t) ∈ D)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z (f (p₀, t, z t)) t) :
    ∃ (U : Set (Space a × Space n)) (Φ : (Space a × Space n) × ℝ → Space n),
      IsOpen U ∧ (p₀, z 0) ∈ U ∧
      AnalyticOnNhd ℝ Φ (U ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ p x, (p, x) ∈ U → Φ ((p, x), 0) = x) ∧
      (∀ p x, (p, x) ∈ U → ∀ t ∈ Icc (0 : ℝ) 1,
        (p, t, Φ ((p, x), t)) ∈ D ∧
        HasDerivAt (fun s => Φ ((p, x), s)) (f (p, t, Φ ((p, x), t))) t) := by
  obtain ⟨U, η, Φ, hU, hU0, hη, hΦa, hΦ0, hΦode, -⟩ :=
    Hilbert16.Flows.exists_analytic_flow_along hD hf p₀ z hroom hz
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-η) (1 + η) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨U, Φ, hU, hU0, hΦa.mono (prod_mono le_rfl hsub), ?_, ?_⟩
  · intro p x hpx
    exact hΦ0 (p, x) hpx
  · intro p x hpx t ht
    exact hΦode (p, x) hpx t (hsub ht)

#print axioms Hilbert16.Blueprint.Packages.analytic_ode_dependence_proof

end Hilbert16.Blueprint.Packages
