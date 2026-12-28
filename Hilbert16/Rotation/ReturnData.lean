import Hilbert16.Blueprint.Dynamics
import Hilbert16.Challenge
import Hilbert16.Flows.AnalyticImplicit
import Hilbert16.Flows.AnalyticReturn
import Hilbert16.Rotation.LocalOrbits
/-!
# Return data from an analytic displacement

The analytic implicit-function theorem provides the zero graph. Geometric isolation prevents
an interval of distinct section roots from representing periodic orbits in one isolating region.
-/

noncomputable section

namespace Hilbert16.Rotation

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Geometric isolation and injectivity of section roots prevent an identically vanishing
displacement germ. -/
theorem displacement_germ_nonzero_of_isolation {V : PolynomialVectorField}
    {C U : Set Plane} {f : ℝ → ℝ} {ρ : ℝ} (orbit : ℝ → Set Plane)
    (hρ : 0 < ρ)
    (hisolation : ∀ C', IsPeriodicOrbit V C' → C' ⊆ U → C' = C)
    (hperiodic : ∀ r, |r| < ρ → f r = 0 → IsPeriodicOrbit V (orbit r) ∧ orbit r ⊆ U)
    (hinjective : ∀ r s, |r| < ρ → |s| < ρ → f r = 0 → f s = 0 →
      orbit r = orbit s → r = s) :
    ¬ ∀ᶠ r in 𝓝 (0 : ℝ), f r = 0 := by
  intro hzero
  obtain ⟨δ, hδ, hδzero⟩ := Metric.eventually_nhds_iff.mp hzero
  let r : ℝ := min ρ δ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrρ : r < ρ := by dsimp [r]; linarith [min_le_left ρ δ]
  have hrδ : r < δ := by dsimp [r]; linarith [min_le_right ρ δ]
  have hrsmall : |r| < ρ := by simpa [abs_of_pos hr] using hrρ
  have h0small : |(0 : ℝ)| < ρ := by simpa using hρ
  have hf0 : f 0 = 0 := hzero.self_of_nhds
  have hfr : f r = 0 := hδzero (by simpa [Real.dist_eq, abs_of_pos hr] using hrδ)
  obtain ⟨hp0, hU0⟩ := hperiodic 0 h0small hf0
  obtain ⟨hpr, hUr⟩ := hperiodic r hrsmall hfr
  have horbit : orbit r = orbit 0 :=
    (hisolation _ hpr hUr).trans (hisolation _ hp0 hU0).symm
  exact hr.ne' (hinjective r 0 hrsmall h0small hfr hf0 horbit)

/-- An analytic displacement transverse in its parameter supplies its own analytic zero graph;
only the orbit correspondence and nontrivial unperturbed germ must be provided. -/
theorem exists_rotation_return_data {V : PolynomialVectorField} {U : Set Plane}
    {D : ℝ × ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hD : AnalyticAt ℝ D (0, 0)) (hD0 : D (0, 0) = 0)
    (hμ : deriv (fun μ => D (0, μ)) 0 ≠ 0)
    (hn : ¬ ∀ᶠ r in 𝓝 (0 : ℝ), D (r, 0) = 0)
    (orbit : ℝ → ℝ → Set Plane)
    (hsimple : ∀ μ r, |μ| < ρ → |r| < ρ →
      D (r, μ) = 0 → deriv (fun s => D (s, μ)) r ≠ 0 →
        orbit μ r ∈ hyperbolicCyclesInSquare (rotate V μ) ∧ orbit μ r ⊆ U)
    (hinjective : ∀ μ r s, |μ| < ρ → |r| < ρ → |s| < ρ →
      D (r, μ) = 0 → D (s, μ) = 0 → orbit μ r = orbit μ s → r = s) :
    Nonempty (RotationReturnData V U) := by
  let A : ℝ →L[ℝ] ℝ := (fderiv ℝ D (0, 0)) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hline : HasDerivAt (fun μ => D (0, μ)) (A 1) 0 :=
    hD.differentiableAt.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0))
  have hA : A 1 ≠ 0 := by rwa [hline.deriv] at hμ
  have hinv : A.IsInvertible :=
    Hilbert16.Flows.ContinuousLinearMap.isInvertible_of_apply_one_ne_zero hA
  obtain ⟨ψ, hψ, hψ0, hgraph⟩ :=
    Hilbert16.Flows.exists_analytic_implicit_root hD hinv hD0
  exact ⟨{
    radius := ρ
    radius_pos := hρ
    displacement := D
    displacement_analytic := hD
    parameter_deriv_ne_zero := hμ
    zeroGraph := ψ
    zeroGraph_analytic := hψ
    zeroGraph_zero := hψ0
    zeroGraph_equation := hgraph
    isolated := hn
    orbit := orbit
    simple_root := hsimple
    root_injective := hinjective }⟩

/-- The analytic displacement and a geometrically isolated orbit determine local rotation data,
without a separate nonzero-germ or analytic-zero-graph hypothesis. -/
theorem exists_rotation_return_data_of_isolation {V : PolynomialVectorField}
    {C U : Set Plane} {D : ℝ × ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hD : AnalyticAt ℝ D (0, 0)) (hD0 : D (0, 0) = 0)
    (hμ : deriv (fun μ => D (0, μ)) 0 ≠ 0)
    (orbit : ℝ → ℝ → Set Plane)
    (hisolation : ∀ C', IsPeriodicOrbit V C' → C' ⊆ U → C' = C)
    (hperiodic : ∀ r, |r| < ρ → D (r, 0) = 0 →
      IsPeriodicOrbit V (orbit 0 r) ∧ orbit 0 r ⊆ U)
    (hsimple : ∀ μ r, |μ| < ρ → |r| < ρ →
      D (r, μ) = 0 → deriv (fun s => D (s, μ)) r ≠ 0 →
        orbit μ r ∈ hyperbolicCyclesInSquare (rotate V μ) ∧ orbit μ r ⊆ U)
    (hinjective : ∀ μ r s, |μ| < ρ → |r| < ρ → |s| < ρ →
      D (r, μ) = 0 → D (s, μ) = 0 → orbit μ r = orbit μ s → r = s) :
    Nonempty (RotationReturnData V U) := by
  have h0small : |(0 : ℝ)| < ρ := by simpa using hρ
  have hn : ¬ ∀ᶠ r in 𝓝 (0 : ℝ), D (r, 0) = 0 :=
    displacement_germ_nonzero_of_isolation (orbit 0) hρ hisolation hperiodic
      (fun r s => hinjective 0 r s h0small)
  exact exists_rotation_return_data hρ hD hD0 hμ hn orbit hsimple hinjective

end Hilbert16.Rotation
