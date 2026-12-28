import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.Boundary.Image
import Hilbert16.Blueprint.Subdivision.Boundary.PlanarDeterminant
import Hilbert16.Blueprint.Subdivision.Boundary.RegularBoundaryArc
import Hilbert16.Blueprint.Subdivision.Boundary.Transverse
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.Flows.PeriodicCurve
/-! # Regular periodic curves and oriented boundary arcs -/

noncomputable section

namespace Hilbert16.BoundaryPassages

open Set Hilbert16.Blueprint
open scoped Topology

/-- The oriented crossing principle for simple regular periodic curves.
The determinant sign is required only at actual intersections. -/
def OrientedSimplePeriodicCrossings : Prop :=
  ∀ (z γ : ℝ → Plane) (T : ℝ) (I : Set ℝ),
    0 < T → ContDiff ℝ 1 z → Function.Periodic z T →
    Set.InjOn z (Ico 0 T) → (∀ s, deriv z s ≠ 0) →
    IsOpen I → IsPreconnected I → ContDiffOn ℝ 1 γ I →
    Set.InjOn γ I → (∀ t ∈ I, deriv γ t ≠ 0) →
    ((∀ s t, t ∈ I → z s = γ t → 0 < planarDeterminant (deriv z s) (deriv γ t)) ∨
      (∀ s t, t ∈ I → z s = γ t → planarDeterminant (deriv z s) (deriv γ t) < 0)) →
    (range z ∩ γ '' I).Subsingleton

theorem solution_contDiff_one {V : PolynomialVectorField} {z : ℝ → Plane}
    (hz : IsSolution V z) : ContDiff ℝ 1 z := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (hz t).differentiableAt, ?_⟩
  have hd : deriv z = V.toFun ∘ z := funext fun t => (hz t).deriv
  rw [hd]
  exact (Hilbert16.Flows.PolynomialVectorField.contDiff V).continuous.comp
    (Hilbert16.Flows.IsSolution.continuous hz)

/-- The pure oriented crossing principle gives the transverse periodic-orbit assertion. -/
theorem transverse_crossings_of_oriented_crossings
    (hcross : OrientedSimplePeriodicCrossings) (V : PolynomialVectorField)
    (A : RegularBoundaryArc) (hA : A.Transverse V)
    (C : Set Plane) (hC : IsPeriodicOrbit V C) : (C ∩ A.image).Subsingleton := by
  obtain ⟨z, T, hz, hT, hperiodic, rfl, hsimple, hregular⟩ :=
    Packages.periodic_curve_proof V C hC
  apply hcross z A.curve T A.interval hT (solution_contDiff_one hz)
    hperiodic hsimple (fun s => by rw [(hz s).deriv]; exact hregular s)
    A.interval_open A.interval_connected (A.analytic.contDiffOn A.interval_open.uniqueDiffOn)
    A.injective A.regular
  rcases hA with hpos | hneg
  · left
    intro s t ht heq
    rw [(hz s).deriv, heq]
    exact hpos t ht
  · right
    intro s t ht heq
    rw [(hz s).deriv, heq]
    exact hneg t ht

/-- A nonconstant periodic polynomial trajectory contains no equilibrium. -/
theorem periodic_orbit_nonzero {V : PolynomialVectorField} {C : Set Plane}
    (hC : IsPeriodicOrbit V C) {x : Plane} (hx : x ∈ C) : V.toFun x ≠ 0 := by
  obtain ⟨z, T, _, _, _, rfl, _, hregular⟩ := Packages.periodic_curve_proof V C hC
  obtain ⟨t, rfl⟩ := hx
  exact hregular t

theorem solution_time_shift {V : PolynomialVectorField} {z : ℝ → Plane}
    (hz : IsSolution V z) (s : ℝ) : IsSolution V (fun t => z (t + s)) := by
  intro t
  simpa [Function.comp_def] using
    (hz (t + s)).scomp t ((hasDerivAt_id t).add_const s)

/-- Periodic polynomial orbits that share one point have the same image. -/
theorem periodic_orbits_eq_of_inter {V : PolynomialVectorField} {C D : Set Plane}
    (hC : IsPeriodicOrbit V C) (hD : IsPeriodicOrbit V D)
    (hinter : (C ∩ D).Nonempty) : C = D := by
  obtain ⟨z, T, hz, _, _, _, rfl⟩ := hC
  obtain ⟨w, U, hw, _, _, _, rfl⟩ := hD
  obtain ⟨x, ⟨s, hs⟩, ⟨t, ht⟩⟩ := hinter
  have heq := Hilbert16.Flows.IsSolution.eq_of_eq
    ((Hilbert16.Flows.PolynomialVectorField.contDiff V).of_le (by norm_num))
    (solution_time_shift hz s) (solution_time_shift hw t) (t₀ := 0)
    (by simpa using hs.trans ht.symm)
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u - s + t, ?_⟩
    have h := congrFun heq (u - s)
    simpa using h.symm
  · rintro ⟨u, rfl⟩
    refine ⟨u - t + s, ?_⟩
    have h := congrFun heq (u - t)
    simpa using h

#print axioms transverse_crossings_of_oriented_crossings
#print axioms periodic_orbit_nonzero
#print axioms periodic_orbits_eq_of_inter

end Hilbert16.BoundaryPassages
