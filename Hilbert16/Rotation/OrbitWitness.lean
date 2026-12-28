import Hilbert16.Blueprint.Dynamics
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.Flows.PeriodicExtension
import Hilbert16.Rotation.Basic
import Hilbert16.Rotation.ChartVariation
import Hilbert16.Rotation.CompactFamily
import Hilbert16.Rotation.ReturnChart
import Hilbert16.Rotation.Section
/-!
# Periodic witnesses for analytic return roots

A closed return segment extends periodically to a global solution. Compact-fiber continuity
keeps every such nearby periodic orbit in any prescribed open neighborhood of the base orbit.
-/

noncomputable section

namespace Hilbert16.Rotation

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- A global solution with a nonzero velocity at one time is nonconstant. -/
theorem solution_nonconstant_of_field_ne_zero {V : PolynomialVectorField} {z : ℝ → Plane}
    (hz : IsSolution V z) {t₀ : ℝ} (hne : V.toFun (z t₀) ≠ 0) :
    ∃ s t : ℝ, z s ≠ z t := by
  by_contra h
  push Not at h
  have hconst : HasDerivAt z 0 t₀ :=
    (hasDerivAt_const t₀ (z t₀)).congr_of_eventuallyEq (Eventually.of_forall (fun s => h s t₀))
  exact hne ((hz t₀).unique hconst)

namespace AnalyticRotationReturn

variable {V : PolynomialVectorField} {z : ℝ → Plane} {T : ℝ}

/-- The signed displacement in the affine return coordinate. -/
def displacement (R : AnalyticRotationReturn V z T) (q : ℝ × ℝ) : ℝ :=
  R.returnCoordinate q - q.1

/-- The displacement is jointly analytic. -/
theorem displacement_analytic (R : AnalyticRotationReturn V z T) :
    AnalyticAt ℝ R.displacement (0, 0) := R.returnCoordinate_analytic.sub analyticAt_fst

@[simp] theorem displacement_base (R : AnalyticRotationReturn V z T) :
    R.displacement (0, 0) = 0 := by simp [displacement, R.returnCoordinate_base]

/-- The parameter derivative of displacement is the parameter derivative of the return
coordinate, since the initial section coordinate is fixed. -/
theorem displacement_parameter_ne_zero (R : AnalyticRotationReturn V z T)
    (hz : IsSolution V z) (hT : 0 < T) (hnonconstant : ∃ s t : ℝ, z s ≠ z t) :
    deriv (fun μ => R.displacement (0, μ)) 0 ≠ 0 := by
  simpa [displacement] using R.returnCoordinate_parameter_ne_zero hz hT hnonconstant

/-- The global candidate orbit image associated with a section coordinate and rotation. -/
def orbit (R : AnalyticRotationReturn V z T) (q : ℝ × ℝ) : Set Plane :=
  range (Hilbert16.Flows.periodicExtension
    (fun t => R.flow ((q.2, R.transversal.parametrize (z 0) q.1), t)) (R.returnTime q))

/-- The field at nearby initial section points stays nonzero. -/
theorem initial_field_eventually_ne_zero (R : AnalyticRotationReturn V z T) :
    ∀ᶠ q in 𝓝 (0, 0), (rotate V q.2).toFun (R.transversal.parametrize (z 0) q.1) ≠ 0 := by
  let F : ℝ × ℝ → Plane := fun q =>
    (rotate V q.2).toFun (R.transversal.parametrize (z 0) q.1)
  have hsec : Continuous (R.transversal.parametrize (z 0)) := by
    change Continuous (fun r : ℝ => z 0 + r • R.transversal.direction)
    fun_prop
  have hfield : Continuous (fun q : ℝ × ℝ => V.toFun (R.transversal.parametrize (z 0) q.1)) :=
    (Hilbert16.Flows.PolynomialVectorField.contDiff V).continuous.comp (hsec.comp continuous_fst)
  have hF : Continuous F := by
    simp only [F, rotate_toFun]
    exact (hfield.fst.sub (continuous_snd.mul hfield.snd)).prodMk
      (hfield.snd.add (continuous_snd.mul hfield.fst))
  have hF0 : F (0, 0) ≠ 0 := by
    intro h
    have hz0 : V.toFun (z 0) = 0 := by simpa [F, rotate_toFun] using h
    exact R.transversal.transverse ((congrArg (fun v : Plane => R.transversal.normal v) hz0).trans (map_zero _))
  exact hF.continuousAt.eventually_mem (isOpen_compl_singleton.mem_nhds hF0)

/-- Every sufficiently near return root has a global nonconstant periodic witness. -/
theorem periodic_orbit_eventually (R : AnalyticRotationReturn V z T) :
    ∀ᶠ q in 𝓝 (0, 0), R.displacement q = 0 → IsPeriodicOrbit (rotate V q.2) (R.orbit q) := by
  filter_upwards [R.returnTime_window, R.initial_mem, R.return_state,
    R.initial_field_eventually_ne_zero] with q hwindow hmem hreturn hfield
  intro hroot
  let γ : ℝ → Plane := fun t => R.flow ((q.2, R.transversal.parametrize (z 0) q.1), t)
  have hsegment : ∀ t ∈ Icc 0 (R.returnTime q),
      HasDerivAt γ ((rotate V q.2).toFun (γ t)) t := by
    intro t ht
    exact R.flow_ode _ _ hmem t ⟨ht.1, ht.2.trans hwindow.2.le⟩
  have hinitial : γ 0 = R.transversal.parametrize (z 0) q.1 := R.flow_initial _ _ hmem
  have hclosed : γ (R.returnTime q) = γ 0 := by
    have hfix : R.returnCoordinate q = q.1 := sub_eq_zero.mp hroot
    exact hreturn.trans ((congrArg (R.transversal.parametrize (z 0)) hfix).trans hinitial.symm)
  let Γ := Hilbert16.Flows.periodicExtension γ (R.returnTime q)
  have hΓ : IsSolution (rotate V q.2) Γ :=
    Hilbert16.Flows.periodicExtension_isSolution hwindow.1 hsegment hclosed
  have hΓ0 : Γ 0 = R.transversal.parametrize (z 0) q.1 :=
    (Hilbert16.Flows.periodicExtension_eq_of_mem_Icc γ hwindow.1 hclosed
      ⟨le_rfl, hwindow.1.le⟩).trans hinitial
  exact ⟨Γ, R.returnTime q, hΓ, hwindow.1,
    Hilbert16.Flows.periodicExtension_periodic γ hwindow.1,
    solution_nonconstant_of_field_ne_zero hΓ (by rwa [hΓ0]), rfl⟩

/-- The whole compact time fiber stays inside a prescribed open neighborhood for nearby
section coordinates and rotation parameters. -/
theorem flow_eventually_mem (R : AnalyticRotationReturn V z T) {U : Set Plane}
    (hU : IsOpen U) (hbaseU : ∀ t : ℝ, z t ∈ U) :
    ∀ᶠ q in 𝓝 (0, 0), ∀ t ∈ Icc (0 : ℝ) (2 * T),
      R.flow ((q.2, R.transversal.parametrize (z 0) q.1), t) ∈ U := by
  apply eventually_forall_mem_of_compact_fiber
    (f := fun p : (ℝ × ℝ) × ℝ => R.flow ((p.1.2, R.transversal.parametrize (z 0) p.1.1), p.2))
    (a := ((0, 0) : ℝ × ℝ)) (K := Icc (0 : ℝ) (2 * T)) isCompact_Icc hU
  · intro t ht
    have hsec : AnalyticAt ℝ
        (fun p : (ℝ × ℝ) × ℝ => R.transversal.parametrize (z 0) p.1.1) ((0, 0), t) :=
      AnalyticAt.comp (g := R.transversal.parametrize (z 0))
        (f := fun p : (ℝ × ℝ) × ℝ => p.1.1) (x := ((0, 0), t))
        (R.transversal.analyticAt_section (z 0) 0) (analyticAt_fst.comp analyticAt_fst)
    have hinput : AnalyticAt ℝ
        (fun p : (ℝ × ℝ) × ℝ => ((p.1.2, R.transversal.parametrize (z 0) p.1.1), p.2)) ((0, 0), t) :=
      ((analyticAt_snd.comp analyticAt_fst).prod hsec).prod analyticAt_snd
    apply AnalyticAt.continuousAt (𝕜 := ℝ)
    exact AnalyticAt.comp (g := R.flow)
      (f := fun p : (ℝ × ℝ) × ℝ => ((p.1.2, R.transversal.parametrize (z 0) p.1.1), p.2))
      (x := ((0, 0), t)) (by simpa using R.flow_analytic _ ⟨R.domain_base, ht⟩) hinput
  · intro t ht
    simpa [R.flow_base t ht] using hbaseU t

/-- The full periodic-extension image stays in the prescribed neighborhood. -/
theorem orbit_eventually_subset (R : AnalyticRotationReturn V z T) {U : Set Plane}
    (hU : IsOpen U) (hbaseU : ∀ t : ℝ, z t ∈ U) :
    ∀ᶠ q in 𝓝 (0, 0), R.orbit q ⊆ U := by
  filter_upwards [R.returnTime_window, R.flow_eventually_mem hU hbaseU] with q hwindow hinside
  rintro x ⟨t, rfl⟩
  have ht : R.returnTime q * Int.fract (t / R.returnTime q) ∈ Ico 0 (R.returnTime q) := by
    simpa [mul_comm] using Int.fract_div_mul_self_mem_Ico (R.returnTime q) t hwindow.1
  exact hinside _ ⟨ht.1, ht.2.le.trans hwindow.2.le⟩

end AnalyticRotationReturn

end Hilbert16.Rotation
