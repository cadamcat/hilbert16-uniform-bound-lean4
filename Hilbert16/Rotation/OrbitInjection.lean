import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.Flows.PeriodicExtension
import Hilbert16.Rotation.OrbitWitness
import Hilbert16.Rotation.ReturnChart
import Hilbert16.Rotation.ReturnGeometry
import Hilbert16.Rotation.Section
import Hilbert16.Rotation.UniformCrossings
/-!
# Distinct section coordinates give distinct nearby orbit images

The normal coordinate is strictly monotone near the initial and return crossings. Compact
separation excludes small section points from the middle of each trajectory segment.
-/

noncomputable section

namespace Hilbert16.Rotation

open Hilbert16.Blueprint Set Filter
open scoped Topology

namespace AnalyticRotationReturn

variable {V : PolynomialVectorField} {z : ℝ → Plane} {T : ℝ}

/-- The initial section point belongs to its candidate orbit image. -/
theorem initial_point_mem_orbit (R : AnalyticRotationReturn V z T) {q : ℝ × ℝ}
    (hq : (q.2, R.transversal.parametrize (z 0) q.1) ∈ R.domain) :
    R.transversal.parametrize (z 0) q.1 ∈ R.orbit q := by
  refine ⟨0, ?_⟩
  simpa [Hilbert16.Flows.periodicExtension] using R.flow_initial _ _ hq

/-- A small section arc meets each sufficiently near candidate orbit only at its own initial
section point. -/
theorem exists_unique_section_intersection (R : AnalyticRotationReturn V z T)
    (hz : IsSolution V z) (hT : 0 < T) (hperiodic : Function.Periodic z T)
    (hinj : InjOn z (Ico 0 T)) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ μ r : ℝ, |μ| < ρ → |r| < ρ →
        R.transversal.parametrize (z 0) r ∈ R.orbit (r, μ)) ∧
      ∀ μ r s : ℝ, |μ| < ρ → |r| < ρ → |s| < ρ →
        R.transversal.parametrize (z 0) s ∈ R.orbit (r, μ) → s = r := by
  obtain ⟨δ, β, hδ, hδT, hβ, hgeometry⟩ :=
    R.exists_uniform_crossing_geometry hz hT hperiodic hinj
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), dist (R.transversal.parametrize (z 0) s) (z 0) < β := by
    have hc := (R.transversal.analyticAt_section (z 0) 0).continuousAt
    exact hc.eventually_mem (by simpa only [LinearTransversal.section_zero] using Metric.ball_mem_nhds (z 0) hβ)
  obtain ⟨η, hη, hηgood⟩ := Metric.eventually_nhds_iff.mp (hgeometry.and R.return_state)
  obtain ⟨σ, hσ, hσnear⟩ := Metric.eventually_nhds_iff.mp hnear
  let ρ : ℝ := min η σ
  have hρ : 0 < ρ := lt_min hη hσ
  have hgood {μ r : ℝ} (hμ : |μ| < ρ) (hr : |r| < ρ) :
      (μ, R.transversal.parametrize (z 0) r) ∈ R.domain ∧
      R.returnTime (r, μ) ∈ Ioo (T - δ) (T + δ) ∧
      StrictMonoOn (fun t => R.normalCoordinate (R.trajectoryFamily ((r, μ), t))) (Icc 0 δ) ∧
      StrictMonoOn (fun t => R.normalCoordinate (R.trajectoryFamily ((r, μ), t)))
        (Icc (T - δ) (T + δ)) ∧
      (∀ t ∈ Icc δ (T - δ), β < dist (R.trajectoryFamily ((r, μ), t)) (z 0)) := by
    apply (hηgood (y := (r, μ)) ?_).1
    have hrη : |r| < η := hr.trans_le (min_le_left _ _)
    have hμη : |μ| < η := hμ.trans_le (min_le_left _ _)
    simpa [Prod.dist_eq, Real.dist_eq] using max_lt hrη hμη
  refine ⟨ρ, hρ, ?_, ?_⟩
  · intro μ r hμ hr
    exact R.initial_point_mem_orbit (q := (r, μ)) (hgood hμ hr).1
  · intro μ r s hμ hr hs hsorbit
    obtain ⟨hmem, hτ, hstart, hend, hmiddle⟩ := hgood hμ hr
    have hreturn : R.flow ((μ, R.transversal.parametrize (z 0) r), R.returnTime (r, μ)) =
        R.transversal.parametrize (z 0) (R.returnCoordinate (r, μ)) := by
      apply (hηgood (y := (r, μ)) ?_).2
      have hrη : |r| < η := hr.trans_le (min_le_left _ _)
      have hμη : |μ| < η := hμ.trans_le (min_le_left _ _)
      simpa [Prod.dist_eq, Real.dist_eq] using max_lt hrη hμη
    have hsnear : dist (R.transversal.parametrize (z 0) s) (z 0) < β := by
      apply hσnear
      simpa [Real.dist_eq] using hs.trans_le (min_le_right η σ)
    have hτpos : 0 < R.returnTime (r, μ) := by linarith [hτ.1]
    obtain ⟨t, ht⟩ := hsorbit
    let u : ℝ := R.returnTime (r, μ) * Int.fract (t / R.returnTime (r, μ))
    have hu : u ∈ Ico 0 (R.returnTime (r, μ)) := by
      simpa [u, mul_comm] using Int.fract_div_mul_self_mem_Ico (R.returnTime (r, μ)) t hτpos
    have hpoint : R.trajectoryFamily ((r, μ), u) = R.transversal.parametrize (z 0) s := ht
    by_cases hu0 : u = 0
    · apply R.transversal.section_injective (z 0)
      calc
        R.transversal.parametrize (z 0) s = R.trajectoryFamily ((r, μ), u) := hpoint.symm
        _ = R.trajectoryFamily ((r, μ), 0) := by rw [hu0]
        _ = R.transversal.parametrize (z 0) r := R.flow_initial _ _ hmem
    · have hup : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have hzero : R.normalCoordinate (R.trajectoryFamily ((r, μ), 0)) = 0 := by
        change R.normalCoordinate (R.flow ((μ, R.transversal.parametrize (z 0) r), 0)) = 0
        rw [R.flow_initial _ _ hmem, R.normalCoordinate_section]
      have hpointzero : R.normalCoordinate (R.trajectoryFamily ((r, μ), u)) = 0 := by
        rw [hpoint, R.normalCoordinate_section]
      have hlastzero : R.normalCoordinate
          (R.trajectoryFamily ((r, μ), R.returnTime (r, μ))) = 0 := by
        change R.normalCoordinate (R.flow ((μ, R.transversal.parametrize (z 0) r), R.returnTime (r, μ))) = 0
        rw [hreturn, R.normalCoordinate_section]
      by_cases huδ : u < δ
      · have hlt := hstart ⟨le_rfl, hδ.le⟩ ⟨hup.le, huδ.le⟩ hup
        change R.normalCoordinate (R.trajectoryFamily ((r, μ), 0)) <
          R.normalCoordinate (R.trajectoryFamily ((r, μ), u)) at hlt
        rw [hzero, hpointzero] at hlt
        exact False.elim ((lt_irrefl 0) hlt)
      · by_cases humid : u ≤ T - δ
        · have hdist := hmiddle u ⟨le_of_not_gt huδ, humid⟩
          rw [hpoint] at hdist
          exact False.elim ((not_lt_of_ge hdist.le) hsnear)
        · have huend : u ∈ Icc (T - δ) (T + δ) := ⟨le_of_not_ge humid, by linarith [hu.2, hτ.2]⟩
          have hτend : R.returnTime (r, μ) ∈ Icc (T - δ) (T + δ) := ⟨hτ.1.le, hτ.2.le⟩
          have hlt := hend huend hτend hu.2
          change R.normalCoordinate (R.trajectoryFamily ((r, μ), u)) <
            R.normalCoordinate (R.trajectoryFamily ((r, μ), R.returnTime (r, μ))) at hlt
          rw [hpointzero, hlastzero] at hlt
          exact False.elim ((lt_irrefl 0) hlt)

/-- Distinct sufficiently near section coordinates have distinct orbit images at each fixed
rotation parameter. -/
theorem exists_orbit_injection_radius (R : AnalyticRotationReturn V z T)
    (hz : IsSolution V z) (hT : 0 < T) (hperiodic : Function.Periodic z T)
    (hinj : InjOn z (Ico 0 T)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ μ r s : ℝ, |μ| < ρ → |r| < ρ → |s| < ρ →
      R.orbit (r, μ) = R.orbit (s, μ) → r = s := by
  obtain ⟨ρ, hρ, hmem, hunique⟩ := R.exists_unique_section_intersection hz hT hperiodic hinj
  refine ⟨ρ, hρ, ?_⟩
  intro μ r s hμ hr hs heq
  have hsection := hmem μ s hμ hs
  rw [← heq] at hsection
  exact (hunique μ r s hμ hr hs hsection).symm

end AnalyticRotationReturn

end Hilbert16.Rotation
